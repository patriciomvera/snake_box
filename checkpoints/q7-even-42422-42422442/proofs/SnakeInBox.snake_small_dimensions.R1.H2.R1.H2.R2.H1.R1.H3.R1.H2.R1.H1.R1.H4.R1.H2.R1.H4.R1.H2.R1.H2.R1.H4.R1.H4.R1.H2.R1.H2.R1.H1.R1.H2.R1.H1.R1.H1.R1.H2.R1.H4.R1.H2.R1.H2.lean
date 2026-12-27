import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 9076861016248450646038) (lf 57349)) (node (lf 11745468587) (lf 9297933711458680799248) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 8855401020266358947884) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 1130534359494672422) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 7969885243834116915238) (lf 42334217707533)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 112162400469046) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 1130538760359821392) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 9002947964452679057476) (lf 1543675923)) (node (lf 1548443) (lf 7895981169550786134046) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9298240000213807661152) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 7969930265536739541004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6241361933) (lf 117653516173379) (lf 9076861061328427384936) (lf 6241361933)) (node (lf 125908377247941) (lf 11677319208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1130493676355878932) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 9076897040647423164430) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3178861) (lf 9002839860469435924516) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 100065222246416) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434513) (lf 963865983540854830) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 1130534360702631992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95118293049477) (lf 774708756708950046) (lf 1153049059096592422) (lf 95118293049477)) (node (lf 134702859460757) (lf 7822239228152575868956) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 123151745400904) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 1130538761970434152) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 95668451000366) (lf 1153055658179723332) (lf 117110136283283)) (node (lf 8389107765) (lf 8264952079822667284510) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 891797947766325260) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 7674521152677973508110) (lf 3260675) (lf 3260675))) (node (node (lf 6509813789) (lf 14227767363) (lf 6509813789) (lf 6509813789)) (node (lf 1035945575395639430) (lf 589864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1130504671606538262) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 7305793440084505690132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 8560226089090658467876) (lf 13221601413)) (node (lf 96218744414351) (lf 9664315408) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579089) (lf 8855446057362144362542) (lf 132505178579089) (lf 132505178579089)) (node (lf 61029808201775) (lf 1130537660042870852) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 81605370723237347941498886) (lf 1080971123556745246) (lf 9002902921859335503928) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 1080976068271784012) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 140753998143606) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546515) (lf 1135006070465912884) (lf 9076843028238220197958) (lf 10671546515)) (node (lf 4228309023) (lf 8265060166213724373022) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 140747891376140) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 7305739393590442262542) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 1135030259721961512) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567)) (node (lf 3375433) (lf 6789140491931134230550) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 878300893047848976) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 7583670289) (lf 7526983236581629083676) (lf 7583670289) (lf 7583670289)) (node (lf 46734814781461) (lf 8265096207105371308084) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695761) (lf 1107994368239648838) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 13086867496) (lf 9003083065844430651448) (lf 1140973581)) (node (lf 3825655861) (lf 131951865233436) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 15033172046) (lf 761931) (lf 761931)) (node (lf 7852466233) (lf 8560036924712169029644) (lf 7852466233) (lf 7852466233))) (node (node (lf 1777815) (lf 117660831105096) (lf 8781713142954398154832) (lf 1777815)) (node (lf 1597507) (lf 783720896249823272) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1130522263255973902) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244321) (lf 9002902898769591320590) (lf 3244321) (lf 3244321))) (node (node (lf 1035927981531652258) (lf 9297870661063897497616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114897932) (lf 963864884029227052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 1107975676541976612) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 7674737329858134196246) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 7969741127546529169444) (lf 286739)) (node (lf 15772016811) (lf 8264925050528321617936) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 123156845821996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 89620667285532) (lf 8560226090190170095654) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 94568469331996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 116560447045686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 1130531064315183192) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 8707836088069808390212) (lf 12013707411)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 9076734909961325903884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873428) (lf 138546787237955) (lf 9076897090125446414440) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 1135006070465789992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 1130511268542185492) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 7231862348601457147924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 8560172045895129923620) (lf 1409392645)) (node (lf 1062952877763674276) (lf 963849490866438160) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 8265060175009817395246) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 891820486613844036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7526974222789667537028) (lf 810737553727979550) (lf 1153055656166457382) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 918820090991411228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1135023662652096584) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 1130537662727225452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 11678277678) (lf 8781587036667273412678) (lf 12147925125)) (node (lf 1548469) (lf 819741998834958366) (lf 1548469) (lf 1548469)) (node (lf 15101304989) (lf 972862741059141644) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 7231862345302922264590) (lf 3449251) (lf 3449251))) (node (node (lf 1297089471254331408) (lf 14362894422) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 48933703852103) (lf 1135019264605519912) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 891797948437413910) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 7969885233938512265236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3416479) (lf 9076734923155465437220) (lf 1105927)) (node (lf 1071952929991475342) (lf 116557896908816) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131955422757008) (lf 138550143057966) (lf 131955422757008) (lf 131955422757008)) (node (lf 1080995317913796782) (lf 936857584546742342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365063) (lf 10603749406) (lf 9076734934150581715000) (lf 87420906365063)) (node (lf 135802102669463) (lf 1080949679992717340) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 116561923440716) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 7674485122781442850828) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282224791) (lf 13087703092) (lf 1153052359779008582) (lf 12282224791)) (node (lf 1564831) (lf 963857187447881758) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 9076626824669780443150) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682631049378) (lf 702640711539064848) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 16912449576) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719)) (node (lf 3490121) (lf 7969732112650693017622) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13356032135) (lf 79170072240144) (lf 7231952430489609371686) (lf 13356032135)) (node (lf 11216124825265393434640) (lf 9297870667660967264284) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135043605) (lf 8855446060660679245876) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1130522267685158992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 138549404860456) (lf 7674737355146901635140) (lf 5435957263)) (node (lf 12416639157) (lf 810734797835272222) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 9298122900026426048596) (lf 680011) (lf 680011)) (node (lf 1693418338862694456) (lf 8560117989505461846028) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14564139157) (lf 589891) (lf 9076897076931306881104) (lf 14564139157)) (node (lf 680003) (lf 954857684640038952) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 1130533258372415502) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 8781587005880947834894) (lf 3227941) (lf 3227941))) (node (node (lf 2751782949) (lf 819734300642836496) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 7822338316140471222316) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161865) (lf 1130511269750145062) (lf 7584161865) (lf 7584161865)) (node (lf 3473749) (lf 9002902903167637831702) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1153012775078117412) (lf 1204357)) (node (lf 3020251173) (lf 7822230214356251344912) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412365) (lf 98967723868206) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930605) (lf 1130512370469748792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 1080971123422527516) (lf 8560262118987189125158) (lf 95118293049483)) (node (lf 93091568025198314593222676) (lf 810733700068573212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 123157516910646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1130537661385048152) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 1135001675037114412) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 2056371) (lf 7822203200455068467230) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741)) (node (lf 17249050849) (lf 8707908114877520871436) (lf 17249050849) (lf 17249050849))) (node (node (lf 2080563215) (lf 963886881576763476) (lf 1153052362329145452) (lf 2080563215)) (node (lf 98530627489893313900199942) (lf 963870381587218472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 1130517865612050452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 8560027921910960783380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 7969885242734605287460) (lf 4630683653)) (node (lf 1062952877763625100) (lf 9664266256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843385361) (lf 1008901980485697582) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 972885282054144068) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980976582788) (lf 107212987498526) (lf 7969876246530466807864) (lf 7527046286980976582788)) (node (lf 1499191) (lf 1080949679992668188) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1080987063388209224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 1130538762238869612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136348821) (lf 98966985883700) (lf 8560262136579375169606) (lf 117110136348821)) (node (lf 12685058221) (lf 86866653675550) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1062934733606715404) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 8560027918612425900046) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 963886874261880872) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 972862741730230294) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8560262109091584475156) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 8781623046772594769956) (lf 2617434119)) (node (lf 3154485289) (lf 123154966773776) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 918833285130944564) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 1044943975603830854) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 95668450738216) (lf 9076770962947600744504) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 9298113862040845713436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 123158993305676) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986913385) (lf 7674521151578461880332) (lf 7986913385) (lf 7986913385))) (node (node (lf 14429905047) (lf 12214362166) (lf 8781623070961850581072) (lf 14429905047)) (node (lf 17248542905) (lf 116558836432926) (lf 17248542905) (lf 17248542905)) (node (lf 6510288977) (lf 882790748645785614) (lf 6510288977) (lf 6510288977)) (node (lf 3440925) (lf 8560172033800502018062) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 95669054717996) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 7969741119849947774998) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006739467) (lf 1134986279256612880) (lf 8707691956389057855526) (lf 1006739467)) (node (lf 1466419) (lf 819740897712603164) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 131953475846196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363561) (lf 1130533262801600592) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5435957261) (lf 783720904101576748) (lf 8781541999571487998020) (lf 5435957261)) (node (lf 499739) (lf 86866653413406) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 9298239993616737894484) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 7969876222341210996748) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 112163272900684) (lf 9076843038133824847960) (lf 253979)) (node (lf 1728707) (lf 1135001672419213352) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 1098963530759962638) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 9002983963562884136974) (lf 3211559) (lf 3211559))) (node (node (lf 7046766631) (lf 1008885487810969616) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 112161729380396) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807456308923179341512744) (lf 1130517866820010022) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408215) (lf 9076734915458884042774) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 7969822192339821985828) (lf 1204359)) (node (lf 3020201997) (lf 819734301850910736) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 100067235512366) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112709673787525) (lf 10469531676) (lf 1153040263003439142) (lf 112709673787525)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 954875276826345544) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 1071984265065775208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981059645083369476) (lf 11543273516) (lf 1153049061109858372) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 810734799177547806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 828747552983023628) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 9076870017950147264524) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 1080980471888609364) (lf 9076897093423981297774) (lf 999903581552459926)) (node (lf 126458200121538) (lf 116553870278696) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 1062934734143586324) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 7231952420594004721684) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1351813) (lf 3424633) (lf 9002902910864219226148) (lf 1351813)) (node (lf 7449468967) (lf 112159850332176) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 116559910174766) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007367613317292) (lf 1062957274601717828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863553039) (lf 107212987547678) (lf 7674737348549831868472) (lf 43433863553039)) (node (lf 65424767508503) (lf 7822338307344378200092) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 16912449608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 1108016358472204398) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447049751) (lf 1008905283517022260) (lf 9076770970644182138950) (lf 47832447049751)) (node (lf 16980091053) (lf 10603790366) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1098963530625744908) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 1153011674090078222) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023300) (lf 14227767336) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 1153049057888632852) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 878287698908119056) (lf 9003056033251550101540) (lf 1237127)) (node (lf 7583686697) (lf 711654505716105244) (lf 7583686697) (lf 7583686697)) (node (lf 16309215443) (lf 8265060178308352278580) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 1071965573368102982) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206245908618) (lf 100066497314856) (lf 9076843020541638803512) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 14227767374) (lf 15101272277) (lf 15101272277)) (node (lf 7986815033) (lf 7674584201973245181964) (lf 7986815033) (lf 7986815033))) (node (node (lf 1237141) (lf 5235081251) (lf 8781695128555888640080) (lf 1237141)) (node (lf 140750240579768) (lf 123155906297886) (lf 140750240579768) (lf 140750240579768)) (node (lf 141302345490641) (lf 1130512367651176462) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408159) (lf 7674737325460087685134) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 711647911196475408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 98967589650476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1071946881670430756) (lf 16577847527) (lf 16577847527)) (node (lf 3408207) (lf 7305793441184017317910) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7969876236634862157862) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1008892084880736284) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 1080963973643829302) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507057856721) (lf 1130534362313244752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 819749694678155308) (lf 7969930296323065118788) (lf 14026940559)) (node (lf 94905178124558540946620442) (lf 1080950779504033822) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 123159664394326) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347548) (lf 7969885229540465754124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 1135019264605519939) (lf 9076897081329353392216) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 918829986595848232) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 140747891392526) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9076842997451894620174) (lf 3326247) (lf 3326247))) (node (node (lf 57728185999397) (lf 7527046280379342618640) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132620) (lf 8855392013067104190508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638249700) (lf 1130531060959739942) (lf 15638249700) (lf 15638249700)) (node (lf 3211609) (lf 8707908120375079010326) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 6789149506826970382372) (lf 90117)) (node (lf 11611234443) (lf 94567664025616) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 117659287601196) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 1098969578946330662) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 878296495806578716) (lf 8560181054193896308774) (lf 42334217805837)) (node (lf 31339638464533) (lf 774704902646890524) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 963870381587415094) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837136) (lf 140751448268880) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422740499) (lf 94568939372588) (lf 9076734940747651481668) (lf 3422740499)) (node (lf 2056381) (lf 8264916051025648255006) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 131956428636256) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 8560226075896518934540) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 123151745400899) (lf 1153051262549065832) (lf 85837127663780156267462668)) (node (lf 1026937276964839618) (lf 98960878764072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892547) (lf 747682760227078164) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 1153055654555844622) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3195245) (lf 7305793448880598712356) (lf 1597579)) (node (lf 130303739125901) (lf 918813493921644560) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1008901980485648430) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 1130537659237564472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479093893) (lf 774706001822973982) (lf 9076861025044543668262) (lf 112710479093893)) (node (lf 134702322458773) (lf 8264961085922410414108) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 131948912164936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1071986464089030764) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537312389) (lf 107214061289518) (lf 7969930297422576746566) (lf 10537312389)) (node (lf 4094009373) (lf 8855247890182446678046) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1153003977508569102) (lf 3293443) (lf 3293443))) (node (node (lf 6509813777) (lf 14228676692) (lf 6509813777) (lf 6509813777)) (node (lf 44535120453701) (lf 954875276826345512) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 882790749182656534) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 7969876226739257507860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8707800041680603316260) (lf 11074183301)) (node (lf 131403384938639) (lf 8265096187314162008080) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353681) (lf 9298167915131978907694) (lf 132506252353681) (lf 132506252353681)) (node (lf 110620845065368920025317422) (lf 1130538759554515012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590043142) (lf 1134996726899245086) (lf 7969930289725995352120) (lf 81605370723245044590043142)) (node (lf 135802505339063) (lf 112160655638556) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 13690847308) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 5534662810227242549260) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 1153049061244076102) (lf 12282159251)) (node (lf 4228243487) (lf 8855355976573503766558) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 140754333827084) (lf 6375989279) (lf 6375989279)) (node (lf 3178773) (lf 7969822180245194080270) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 6420169578360718196752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 15033172008) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535)) (node (lf 3408201) (lf 7231862349700968775702) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355835527) (lf 107212047974416) (lf 1153051257985663012) (lf 13355835527)) (node (lf 7583637521) (lf 7895918118056491204636) (lf 7583637521) (lf 7583637521)) (node (lf 64327403610181) (lf 116560312827956) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 1130538759688732742) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973581) (lf 116559171977256) (lf 9076897063737167347768) (lf 1140973581)) (node (lf 3825655849) (lf 138548935098396) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 16107044942) (lf 761883) (lf 761883)) (node (lf 7047159865) (lf 7305739392490930634764) (lf 7047159865) (lf 7047159865))) (node (node (lf 14564139159) (lf 131952334995528) (lf 9076861048134287851600) (lf 14564139159)) (node (lf 565315) (lf 94562832187432) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1044920335231418382) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 9076689875064563744782) (lf 3277089) (lf 3277089))) (node (node (lf 1035923583015338118) (lf 86871082516496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1080958476085690412) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 7969885235038023893014) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 95667175669776) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644899552838074382) (lf 131952938975276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722712141) (lf 882806692436803640) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321394720907) (lf 107212853329948) (lf 8781587019075087368230) (lf 86321394720907)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 8265105215404137693238) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 1062968269717995608) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 1008900880973979692) (lf 8781623064364780814404) (lf 14161191059)) (node (lf 2056383) (lf 783713201413275678) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130481581190922252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 8560262104693537964044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 138551552344142) (lf 1153055660595642472) (lf 990895282651873420)) (node (lf 8412670172895966150788) (lf 12080021544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 891797948303196180) (lf 1925283) (lf 1925283)) (node (lf 3473717) (lf 7305649324896429572116) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 9002893903664964468772) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1008885487811231760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 112161863598126) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 1130512371275055172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046280383705464964) (lf 810734798842003486) (lf 1153056755678101542) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 85767142047772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 14227767368) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1108015258624950299) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 11677491246) (lf 9002947965552190685254) (lf 14295408773)) (node (lf 1548461) (lf 7896026205547059920926) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 1130522263121756172) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023))) (node (node (lf 158336117096464) (lf 1135030262339436640) (lf 158336117096464) (lf 158336117096464)) (node (lf 57729796874311) (lf 13690830888) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1130512368188047382) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 8560181044298291658772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1153035864822644772) (lf 1543626759)) (node (lf 1071961176664260750) (lf 117657408552976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069898653840) (lf 819754093462863924) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1080995317913796782) (lf 1130517868967493702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 13087522846) (lf 8560262128882793775160) (lf 96216999387271)) (node (lf 135801968418983) (lf 10469621788) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 117661435084876) (lf 6510288981) (lf 6510288981)) (node (lf 135805928128694) (lf 7969633027961332547596) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14429708439) (lf 918834384642531382) (lf 9076897071433748742214) (lf 14429708439)) (node (lf 12819292335) (lf 10603839518) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 747682759824424974) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211543) (lf 7305793436785970806798) (lf 3211543) (lf 3211543))) (node (node (lf 1026915284114751620) (lf 702640711941718032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 783720898397323308) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663)) (node (lf 3375437) (lf 8560027923010472411158) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187975) (lf 107212048023568) (lf 7305739406784581795878) (lf 1187975)) (node (lf 1369155862459154448) (lf 86871887822876) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 102762974726248130400632900) (lf 9298167918430513791028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1044949473161969744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957263) (lf 138551552344104) (lf 7969885260326791331908) (lf 5435957263)) (node (lf 12416639157) (lf 819741997224230942) (lf 12416639157) (lf 12416639157)) (node (lf 1007699) (lf 117661971955796) (lf 1007699) (lf 1007699)) (node (lf 1693418338057388088) (lf 8707691942095406694412) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1777849) (lf 1597512) (lf 8707908156658962727000) (lf 1777849)) (node (lf 1614019) (lf 963864884028997672) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 1071941932995690510) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309861) (lf 9076734911060837531662) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174565) (lf 79169669365776) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 8265060173910305767468) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161833) (lf 891803996086911014) (lf 7584161833) (lf 7584161833)) (node (lf 3490133) (lf 7969930271034297679894) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7231952429390097743908) (lf 1335429)) (node (lf 3020251149) (lf 8264952072126085890064) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 819750794927980590) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 936849887965347896) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093899) (lf 1134996726765027356) (lf 8781623047872106397734) (lf 112710479093899)) (node (lf 101716973740197) (lf 7822230220953321111580) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 131953610063926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 1130538760896692312) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1135001672419401772) (lf 8781695121958818873412) (lf 1220629)) (node (lf 1400987) (lf 7895990176750040891422) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130493675819008012) (lf 8389402717) (lf 8389402717)) (node (lf 17248952545) (lf 9003056020057410568204) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572064459407374) (lf 1008922871206674499) (lf 9076897092324469669996) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 1080963973643681832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1130522263658627092) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7231871355800711905300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 1433647) (lf 7822338300747308433424) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1080959575597367342) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 1130522266879852612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 918821190502998046) (lf 8560172056890246201400) (lf 1171471)) (node (lf 31339772796951) (lf 1134992876326420508) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 15033172040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 140754334613612) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957683957892) (lf 98961281540148) (lf 8707836089169320017990) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 954849988058873886) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1130533258238197772) (lf 14832738461) (lf 14832738461)) (node (lf 3195149) (lf 8781388847497343172622) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1008922871206674472) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 9076770943156391444500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 9002983975657512042532) (lf 4764917767)) (node (lf 3154485265) (lf 9298239956233342550032) (lf 3154485265) (lf 3154485265)) (node (lf 7718215763) (lf 98961281581108) (lf 7718215763) (lf 7718215763)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 107214061027368) (lf 1153040264211398712) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 131955086458956) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913369) (lf 6789140486433576091660) (lf 7986913369) (lf 7986913369))) (node (node (lf 118209782145171) (lf 13087719478) (lf 9002983999846767853648) (lf 118209782145171)) (node (lf 17248526521) (lf 8855401012569777553438) (lf 17248526521) (lf 17248526521)) (node (lf 12986944728738600517712) (lf 882783600545136654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 8707745986390446866446) (lf 3490077) (lf 3490077))) (node (node (lf 30239724216359) (lf 6641539514444890226704) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 7527082324569524437036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 9076545764274534137878) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9002839861568947552294) (lf 9597722763)) (node (lf 3691421747) (lf 85766739132444) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 138550545711156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 1071971067906097179) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 663569) (lf 878297596391964716) (lf 9002902928456405270596) (lf 663569)) (node (lf 1007677) (lf 954849988058611742) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 131955623329876) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 954875276826345539) (lf 1153049062452035672) (lf 1286299)) (node (lf 1613893) (lf 11543085096) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1130537656418992142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 9076770939857856561166) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999399) (lf 9664004112) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 1080958476085739564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 972868789379727398) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424599) (lf 8560262110191096102934) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 8560118002699601379364) (lf 1335431)) (node (lf 7315234853) (lf 7527091316375616405520) (lf 7315234853) (lf 7315234853)) (node (lf 44535523123217) (lf 918829986596061230) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 1130531062167699512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293082253) (lf 13087506460) (lf 8707908129171172032550) (lf 95118293082253)) (node (lf 101716973625493) (lf 819740898920677404) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 1080976068271767624) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 13087637548) (lf 8781713136357328388164) (lf 10537312403)) (node (lf 1548349) (lf 810734799580200990) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1130504670935449612) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 9076897039547911536652) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 1135023665269669972) (lf 1153055660998295662) (lf 999903581552459918)) (node (lf 117661100425350) (lf 117653516124200) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 7305739396888977145876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3449251) (lf 9076689887159191650340) (lf 1613957)) (node (lf 4228243471) (lf 954842291477528592) (lf 4228243471) (lf 4228243471)) (node (lf 101553901350691461164236816) (lf 8265105211006091182126) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 1130533261996294212) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 954849988058832926) (lf 7969885253729721565240) (lf 43433863667727)) (node (lf 65424633258007) (lf 7896125283639350624284) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 954875276826361932) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 1130538762373087342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10256632915856606773254) (lf 1008905279020490804) (lf 8707908146763358076998) (lf 10256632915856606773254)) (node (lf 16980091037) (lf 918821190637289502) (lf 16980091037) (lf 16980091037)) (node (lf 6510338127) (lf 1130537656284774412) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 7674593210272011567118) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 16913031292) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 1080981565829988392) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 9076861015148939018260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 878288798419763216) (lf 9076843009546522525732) (lf 1368199)) (node (lf 7583686673) (lf 6420178592157042720796) (lf 7583686673) (lf 7583686673)) (node (lf 14430134419) (lf 9298077846437966217268) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206245908614) (lf 10939334696) (lf 1153049060304551992) (lf 783713206245908614)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 1008923970718318670) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986683961) (lf 7969732107153134878732) (lf 7986683961) (lf 7986683961))) (node (node (lf 12416376981) (lf 10939383880) (lf 9003056057440805912656) (lf 12416376981)) (node (lf 17181425852) (lf 9298239963929923944478) (lf 17181425852) (lf 17181425852)) (node (lf 123709890961617) (lf 936833944174329870) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440927) (lf 7969885230639977381902) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952352403462) (lf 7895918111459421437968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827885064449117683724) (lf 100067101294636) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 1130534359360454692) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 7969876227838769135638) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155085) (lf 878288799225069596) (lf 8560172046994641551398) (lf 1155085)) (node (lf 16308953267) (lf 1080949679992406044) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 1135007169977581622) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347153) (lf 1098992668690514000) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14026940557) (lf 94568939323436) (lf 8560226106682844512324) (lf 14026940557)) (node (lf 1564861) (lf 10603528222) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 9298239994716249522262) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 8560181039900245147660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1153055659521900632) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 95662746484776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 140747018821646) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 1153049057485979662) (lf 3457325) (lf 3457325))) (node (node (lf 7046897705) (lf 774698305979777040) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 9298113870836938735660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108036326) (lf 1062940781927301158) (lf 16108036326) (lf 16108036326)) (node (lf 3277145) (lf 9003056025554968707094) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 7305658340891777351716) (lf 90119)) (node (lf 15772000427) (lf 783705504831881232) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 8855446056262632734764) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 80999653353768227677749252) (lf 878297595318222876) (lf 8707755006783841157158) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 7527046286976412385308) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1008906378532208694) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731804368) (lf 140754334384208) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570224147) (lf 107213927071788) (lf 1153035866970128452) (lf 5570224147)) (node (lf 1564851) (lf 8855211861385427648542) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 138553498501216) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 8707800028486463782924) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 846763051944411276) (lf 131948912164931) (lf 9003083092232709718120) (lf 846763051944411276)) (node (lf 954875284410613892) (lf 954862082686615592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892515) (lf 1130494775867523092) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 6051207677487115059220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 79170072281104) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1080959575597318190) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 1130538758749208632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 878296495940796446) (lf 9076870032243798425638) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 9297978754052024352796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 639048) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1130534364192292972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147990677) (lf 954870335063883822) (lf 8560226107782356140102) (lf 12147990677)) (node (lf 8389107757) (lf 9297969747952281223198) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 936833944040112140) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 6125057700878335901710) (lf 3350935) (lf 3350935))) (node (node (lf 6509797393) (lf 1008923977362178134) (lf 6509797393) (lf 6509797393)) (node (lf 48933166964805) (lf 1008918473160097832) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 882787998591647766) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 8781587017975575740452) (lf 13221666949)) (node (lf 855780147877691534) (lf 8855391997673941401616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131956429430988) (lf 123156980039726) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 140750642962500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365067) (lf 1134993975838007326) (lf 8560226100085774745656) (lf 87420906365067)) (node (lf 101717107859607) (lf 954848888547295260) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 8855392030659290234956) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429642899) (lf 12080930868) (lf 8781713137456840015942) (lf 14429642899)) (node (lf 1564855) (lf 9298077834343338311710) (lf 1564855) (lf 1564855)) (node (lf 15101321431) (lf 698140415144149006) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 8560117990604973473806) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 6641530507245635469328) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 1135039055815114792) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231)) (node (lf 3424585) (lf 7305649325995941199894) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 918813493921603600) (lf 9076897052742051069988) (lf 11208417415)) (node (lf 1369119578441187344) (lf 8264852999531353325596) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 48933972254741) (lf 8265105214304626065460) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 140754334302278) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361898509) (lf 117658683621416) (lf 1153055657374416952) (lf 44531361898509)) (node (lf 3825639465) (lf 774706000279437342) (lf 3825639465) (lf 3825639465)) (node (lf 778323) (lf 16912449614) (lf 778323) (lf 778323)) (node (lf 1693418338862825560) (lf 7674674273965792755724) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1515669) (lf 131954482479176) (lf 9003083079038570184784) (lf 1515669)) (node (lf 581699) (lf 918828887084204072) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1130531059349127182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 7969930266636251168782) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981061849222) (lf 774698303698042896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 11543314476) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 1130504672680280102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391829) (lf 8560181045397803286550) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 8781397866791225835556) (lf 1106053)) (node (lf 8633859947400709554314) (lf 810727102596153360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 138550008840236) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 1130511270958104632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 954870333855924252) (lf 9002947947960004640806) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 117659958689846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1130533263338471512) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 9002983993249698086980) (lf 14161207443)) (node (lf 1466539) (lf 7527055295275178770462) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 698139315498287116) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8707836057283482812428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414155484147122316) (lf 639043) (lf 1153056760107286632) (lf 8117414155484147122316)) (node (lf 1630279) (lf 100060390408232) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 7674584206371291693076) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 9076680879959936892964) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1080943082922901520) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 954858784151945262) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 936856485035114564) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980976582794) (lf 878300893987373086) (lf 7305793459875714990136) (lf 7527046286980976582794)) (node (lf 9002857884217955877012) (lf 954848888547246108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1008923970718318664) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 1108015261108060268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 13087653934) (lf 9076734941847163109446) (lf 14295670933)) (node (lf 1548445) (lf 8264961087021922041886) (lf 1548445) (lf 1548445)) (node (lf 16980353237) (lf 1044920335097200652) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 7674584203072756809742) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1135030259721961539) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 123151745400872) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 936833944711200790) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 8707754996888236507156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 1071961176664227982) (lf 8855446040869469945872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430928) (lf 8264961099116549947444) (lf 131956429430928) (lf 131956429430928)) (node (lf 131957436268718) (lf 972886381565771846) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96217938927759) (lf 94568939094056) (lf 8707836081472738623544) (lf 96217938927759)) (node (lf 135802505322663) (lf 7896161312436369653788) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 8855446073854818779212) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 8559928838321111941132) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159239) (lf 954863182198366262) (lf 1153055658313941062) (lf 12282159239)) (node (lf 12819292319) (lf 8855392005370522796062) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7674728318260832927758) (lf 3277079) (lf 3277079))) (node (node (lf 1026919682161262724) (lf 85771570872336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710789) (lf 7895990184446622285868) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 936838892849070116) (lf 7986798631) (lf 7986798631)) (node (lf 3391821) (lf 9002749780780306956310) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187973) (lf 954842291477438480) (lf 7969822193439333613606) (lf 1187973)) (node (lf 1369155862459121680) (lf 774704900767809564) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 102762089264516544363790356) (lf 123157382692916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1130531063778312272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 139277) (lf 1335336) (lf 8560181070686570725444) (lf 139277)) (node (lf 1515703) (lf 86866250760222) (lf 1515703) (lf 1515703)) (node (lf 104576584825608356753915930) (lf 9298167936022699835476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693417238545760312) (lf 7305793435686459179020) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118759605059732) (lf 112161125417036) (lf 8781695132953935151192) (lf 118759605059732)) (node (lf 1630403) (lf 1008900880973791272) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1071934784895041550) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 8560262105793049591822) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 79170072018960) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 8855355984270085161004) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 1130512369261789222) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 8560226081394077073430) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 7305739405685070168100) (lf 1597573)) (node (lf 7315234859) (lf 9297969740255699828752) (lf 7315234859) (lf 7315234859)) (node (lf 44535523155985) (lf 7896026214343152943150) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792233005) (lf 1130517868027969592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 1135014318951071772) (lf 9002983976757023670310) (lf 86321394720901)) (node (lf 99517816152213) (lf 8855247889082935050268) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1062977065811017832) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1135014320024813612) (lf 9003056050843736145988) (lf 46732801187861)) (node (lf 2056363) (lf 8264925058224903012382) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 747682759690207244) (lf 6510321693) (lf 6510321693)) (node (lf 141304157569248) (lf 1153049057351761932) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 855771350710796430) (lf 1008922877850550356) (lf 1153055660864077932) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 12214255656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 7969741118750436147220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3252619) (lf 8707755005684329529380) (lf 1155205)) (node (lf 3154468879) (lf 8855355968876922372112) (lf 3154468879) (lf 3154468879)) (node (lf 101553310987325458780586000) (lf 11677581358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9298240007368015970476) (lf 1044942876092203076) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603766799) (lf 918841536971112478) (lf 9002893914660080746552) (lf 25840603766799)) (node (lf 31339772698647) (lf 10469572636) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1135039055815114824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 1130537662861443182) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 954862087988478004) (lf 8781623065464292442182) (lf 1237015)) (node (lf 16980091061) (lf 963857187447832606) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1071941932861472780) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 9002749776382260445198) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 1080980466318344232) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 8707908119275567382548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 107212852977692) (lf 9076770951952484466724) (lf 4765048839)) (node (lf 7583686701) (lf 131951059927056) (lf 7583686701) (lf 7583686701)) (node (lf 14430150867) (lf 1008905279020531764) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1062958374113345606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 711647915559436422) (lf 98966985670696) (lf 8707908139066776682552) (lf 711647915559436422)) (node (lf 9076653869361651925142) (lf 8265105201110486532124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 138552156323916) (lf 14564384981) (lf 14564384981)) (node (lf 7986913337) (lf 7231862344203410636812) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488007) (lf 112161125400648) (lf 9076770976141740277840) (lf 100615985488007)) (node (lf 12752224440) (lf 9298122870339612098590) (lf 12752224440) (lf 12752224440)) (node (lf 123710025179345) (lf 1130511268139532302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 9002893891570336563214) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 6715326490739862650896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 7822230229749414133804) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863)) (node (lf 3539277) (lf 7305739397988488773654) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11476770955) (lf 9663963152) (lf 9076626837863919976486) (lf 11476770955)) (node (lf 12282405043) (lf 918820090991149084) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 918834384642572342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363537) (lf 1071971070926241872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956877) (lf 810742501865848876) (lf 9076689904751377694788) (lf 9731956877)) (node (lf 417835) (lf 963857187447570462) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 138552693194836) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 8707745985290935238668) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 1008918473160097859) (lf 8781713147352444665944) (lf 1302683)) (node (lf 46734412161093) (lf 819750793317302312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1107970730014720014) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 8707908115977032499214) (lf 3260711) (lf 3260711))) (node (node (lf 3825541157) (lf 6420241635954756255760) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 11543363628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033582820) (lf 1130522264866586662) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473751) (lf 9002983967960930648086) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 8707691955289546227748) (lf 1597575)) (node (lf 7315234829) (lf 819734302253563920) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192783) (lf 95662746697774) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 1062950677531951160) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479126669) (lf 89620801191966) (lf 9003056034351061729318) (lf 112710479126669)) (node (lf 134702591025317) (lf 7527091322972686172188) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 13690830920) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 1099005862830047336) (lf 8389566579) (lf 8389566579))) (node (node (lf 12147925139) (lf 95668450951214) (lf 9076861041537218084932) (lf 12147925139)) (node (lf 4094074925) (lf 7822230222052832739358) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 882790748511567884) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 6051198666989325418510) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140077751713934) (lf 1135023662652096579) (lf 1153056760509939822) (lf 8191210140077751713934)) (node (lf 126457193447558) (lf 123151745351720) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 747682760361295894) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 1153030367264423972) (lf 10000375941)) (node (lf 7449468943) (lf 1080943082922950672) (lf 7449468943) (lf 7449468943)) (node (lf 132506252353741) (lf 8855401021365870575662) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 1071964473856475204) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81604190059559036492267526) (lf 954870333990141982) (lf 8560181064089500958776) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 963882476215320652) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 140754334629998) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 1080962877555081268) (lf 8781695123058330501190) (lf 10256777031044682629126)) (node (lf 1564735) (lf 7822338308443889827870) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1107970729880502284) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 7969741115451901263886) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 5829873768000938803216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 14362001448) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1130537656955863062) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 9076870022348193775636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 878296495001272336) (lf 1153049058962374692) (lf 1630343)) (node (lf 3020234769) (lf 6641539521041959993372) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 112162266251316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 1130537660177088582) (lf 7584211049) (lf 7584211049))) (node (node (lf 783713206178758790) (lf 13086818344) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1080981565829988430) (lf 778333) (lf 778333)) (node (lf 7852597337) (lf 8560027917512914272268) (lf 7852597337) (lf 7852597337))) (node (node (lf 14563860629) (lf 13086867528) (lf 9076843033735778336848) (lf 14563860629)) (node (lf 17181425848) (lf 131951999451166) (lf 17181425848) (lf 17181425848)) (node (lf 141302345474265) (lf 1130517865209397262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 8560181040999756775438) (lf 3473695) (lf 3473695))) (node (node (lf 100617059360903) (lf 8264852992934283558928) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 918828887084433452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1098968477287219236) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 8560172038198548529174) (lf 3178833) (lf 3178833)))) (node (node (node (lf 24740957921293) (lf 89620666974236) (lf 8707745999584586399782) (lf 24740957921293)) (node (lf 16308920467) (lf 1134992876326158364) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 12214403126) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314385) (lf 1130537660848177232) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114358941237388) (lf 107213927022636) (lf 8707800059272789360708) (lf 114358941237388)) (node (lf 1548467) (lf 6420241643651337650206) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 131955757547606) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 8707754992490189996044) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1946329101) (lf 13690830915) (lf 1153056759033544792) (lf 1946329101)) (node (lf 97926681115941660810297348) (lf 963865983540641832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 140754333843470) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 9076861011850404134926) (lf 3178801) (lf 3178801))) (node (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 116559775957036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16108036324) (lf 1130533259983028262) (lf 16108036324) (lf 16108036324)) (node (lf 3359067) (lf 9076843001849941131286) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 7674593222366639472676) (lf 155659)) (node (lf 11745452171) (lf 783705505234534416) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 9298167914032467279916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 1107976778201088038) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 918841536836894748) (lf 7969930279830390702118) (lf 81000833945388945089052676)) (node (lf 64324987297813) (lf 8855211860285916020764) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 12214452278) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011597586640) (lf 1044953871208480856) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10134659219) (lf 954857684640227372) (lf 8560262135479863541828) (lf 10134659219)) (node (lf 1564843) (lf 9297933719155262193694) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 138554572243056) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 9002947933666353479692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990878240020267148) (lf 131954482479182) (lf 1153052362060709992) (lf 990878240020267148)) (node (lf 1026932878448541828) (lf 1008905279020367912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 882790749048438804) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 6789140490831622602772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3309933) (lf 7969876235535350530084) (lf 1089541)) (node (lf 846771849111306380) (lf 954842291477479440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 11677532206) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091565) (lf 891820488761327684) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6346382602072256233604) (lf 783715955963707422) (lf 9076897053841562697766) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 100066027552796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1080980466318344264) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1099008061853302892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295474325) (lf 1135014320159031342) (lf 8707800060372300988486) (lf 14295474325)) (node (lf 8389107741) (lf 98966650126366) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1130517865075179532) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 6789140487533087719438) (lf 3416479) (lf 3416479))) (node (node (lf 158331687895056) (lf 14362001475) (lf 158331687895056) (lf 158331687895056)) (node (lf 57729259987013) (lf 1080976068271767592) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 9076680871163843870740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 1071961176664260774) (lf 9298113855443775946768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734800) (lf 131953073193006) (lf 123159329734800) (lf 123159329734800)) (node (lf 131957436268774) (lf 140754334285892) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 96216999387275) (lf 1135014319085289502) (lf 8781587028970692018232) (lf 96216999387275)) (node (lf 135802102669479) (lf 963856087936253980) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 9298113888429124780108) (lf 5973401673) (lf 5973401673)) (node (lf 135805928259798) (lf 7305550241306580729868) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546503) (lf 12080144436) (lf 9076861042636729712710) (lf 10671546503)) (node (lf 1564847) (lf 112160789856286) (lf 1564847) (lf 1564847)) (node (lf 15101321375) (lf 1130485979371716622) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 9002839848374808018958) (lf 3277077) (lf 3277077))) (node (node (lf 810742502000967812) (lf 6715317483540607893520) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053954476615417994) (lf 16107044904) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 1130511269615927332) (lf 7449927751) (lf 7449927751)) (node (lf 3457353) (lf 7674584207470803320854) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 918841536031588368) (lf 1153055656032239652) (lf 13355901063)) (node (lf 1369155862459154472) (lf 8855148809891132719132) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327403610133) (lf 117659824472116) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161873) (lf 972891879123910736) (lf 7584161873) (lf 7584161873))) (node (node (lf 139279) (lf 131952334995496) (lf 1153056756886061112) (lf 139279)) (node (lf 1405154423445291048) (lf 783713199668396062) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 778315) (lf 8265105231896812109908) (lf 778315) (lf 778315)) (node (lf 1693418338862825528) (lf 7969822179145682452492) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1777813) (lf 138551552344136) (lf 9076870055333542608976) (lf 1777813)) (node (lf 614467) (lf 94563234840616) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 1062934733740933134) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 8560226076996030562318) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 783705503087001616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 918828887218683948) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 882796796832153638) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 8707754997987748134934) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 9002758795676143108132) (lf 1138821)) (node (lf 1417261) (lf 810727102998806544) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 8264952088618760306734) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930637) (lf 891813891691561016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 1080949679992627228) (lf 9076734924254977064998) (lf 112709673787531)) (node (lf 93091568025196665124454420) (lf 810733699665920028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 9298167919530025418806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1130534362850115672) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 1080971124496269356) (lf 9076770969544670511172) (lf 14161436819)) (node (lf 1466523) (lf 783713201815928862) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749)) (node (lf 17249050865) (lf 9076770938758344933388) (lf 17249050865) (lf 17249050865))) (node (node (lf 1302559) (lf 1597518) (lf 9076870070726705397868) (lf 1302559)) (node (lf 47834058006599) (lf 100060793061416) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 936833944576983060) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 7969732111551181389844) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 7674737337554715590692) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1134986279256653840) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 963865983540903982) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167116) (lf 1130517868833275972) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046286980775231620) (lf 86866250981406) (lf 7674728341350577111096) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 963856087936204828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 14362001480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 1108015258960576620) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626117) (lf 918833285130903604) (lf 1153035867104346182) (lf 99516339626117)) (node (lf 2072765) (lf 100066161770526) (lf 2072765) (lf 2072765)) (node (lf 14832803997) (lf 1130531059214909452) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 7969732108252646506510) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 639016) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1130517865746268182) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 8560226080294565445652) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 8707836070477622345764) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 9298167898639304491024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 100067638165556) (lf 1728595) (lf 1728595)) (node (lf 131957436235950) (lf 1130522267014070342) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96217938911371) (lf 107213926793256) (lf 9002983986652628320312) (lf 96217938911371)) (node (lf 135801968320663) (lf 8855392004271011168284) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 9298167931624653324364) (lf 6510288969) (lf 6510288969)) (node (lf 135805122822326) (lf 6051207673089068548108) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14429642887) (lf 1135007169977540662) (lf 8560262142076933308496) (lf 14429642887)) (node (lf 12819226783) (lf 9298113863140357341214) (lf 12819226783) (lf 12819226783)) (node (lf 6510338137) (lf 1130504671069667342) (lf 6510338137) (lf 6510338137)) (node (lf 3391773) (lf 7969876223440722624526) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 711647908646338576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 8855220876281263800364) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 1130522264732368932) (lf 6912794663) (lf 6912794663)) (node (lf 3440973) (lf 9076536757075279380502) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9664774276) (lf 1008885487811190800) (lf 8560118003799113007142) (lf 9664774276)) (node (lf 1369155862324903952) (lf 783712100156768284) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 102762974726248130400632852) (lf 9298239976024551850036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1062963871671484496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957261) (lf 1597480) (lf 8707755023276515573828) (lf 5435957261)) (node (lf 1515701) (lf 918821190502776862) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 123159530176596) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 7674728317161321299980) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 112155421147203) (lf 9003056061838852423768) (lf 237595)) (node (lf 1663171) (lf 1080958476085461032) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 1130534357884059662) (lf 827427) (lf 827427)) (node (lf 3162407) (lf 8781623034677966864398) (lf 3162407) (lf 3162407))) (node (node (lf 3825541159) (lf 954842291477217296) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 9298077842039919706156) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047028777) (lf 936839992360697894) (lf 7047028777) (lf 7047028777)) (node (lf 3359063) (lf 9002947939163911618582) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 7674674287159932289060) (lf 1138823)) (node (lf 24741897609229) (lf 98965710602256) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 8264961095818015064110) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 1130522266074546232) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95117487743109) (lf 10469269532) (lf 9076770953051996094502) (lf 95117487743109)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 112155421147208) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 11544059948) (lf 9076843027138708570180) (lf 10182981046450943836164)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 1130494775330652172) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 9076861010750892507148) (lf 3162371) (lf 3162371))) (node (node (lf 999886538786652302) (lf 1080980466318344259) (lf 1153056760375722092) (lf 999886538786652302)) (node (lf 98531217821735768159698950) (lf 5235081256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 8560036929110215540756) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3408249) (lf 8781541981979301953572) (lf 1220741)) (node (lf 3154436111) (lf 9298077826646756917264) (lf 3154436111) (lf 3154436111)) (node (lf 101553901283135817486237712) (lf 8265096203806836424750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298226494919463764140) (lf 1130531062973005892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789811215) (lf 89620801503262) (lf 9076680890955053170744) (lf 43432789811215)) (node (lf 65424767508519) (lf 918820091125661724) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 16107044936) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 1108016360619688046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327047) (lf 954870335466537012) (lf 9002983994349209714758) (lf 30238650327047)) (node (lf 12684992669) (lf 1008893184392626206) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 9076536752677232869390) (lf 3260685) (lf 3260685))) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 1135023662652096552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1062934734277804054) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 9076843000750429503508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 116561319460899) (lf 8707908128071660404772) (lf 1171591)) (node (lf 3154452497) (lf 138548129792016) (lf 3154452497) (lf 3154452497)) (node (lf 14295916691) (lf 12080185396) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1130533262130511942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783705509597364358) (lf 107214463729704) (lf 9003056044246666379320) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 8855401011470265925660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1080980466318344270) (lf 15101272279) (lf 15101272279)) (node (lf 7986815065) (lf 7305649320498383061004) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551422750854) (lf 112163272884296) (lf 8707908152260916215888) (lf 7896026205551422750854)) (node (lf 140750240579768) (lf 117658348077086) (lf 140750240579768) (lf 140750240579768)) (node (lf 141302345490649) (lf 891797947900542990) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 9076680867865308987406) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 711647910793822224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 8264952087519248678956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 8560117995003019984918) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11476787339) (lf 9664225296) (lf 7305793449980110340134) (lf 11476787339)) (node (lf 12148170899) (lf 954848888546983964) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1008906378532159542) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347177) (lf 1071971068778758224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114908697059469) (lf 810742495423397932) (lf 1153030369411907652) (lf 114908697059469)) (node (lf 1007667) (lf 1008893184392364062) (lf 1007667) (lf 1007667)) (node (lf 1810587) (lf 8855446079352376918102) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 7674737324360576057356) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 1080976073842098252) (lf 9076861052532334362712) (lf 1269907)) (node (lf 55531042086981) (lf 95662343831592) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 1130538755930636302) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 9003056021156922195982) (lf 3309863) (lf 3309863))) (node (node (lf 7046766629) (lf 774698305577123856) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 8265096202707324796972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033582820) (lf 1044926383417786406) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490135) (lf 9076770944255903072278) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 8781478931584518651940) (lf 1204363)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 954858784151896110) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 1130533261190987832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552868493) (lf 107212987236382) (lf 9076843010646034153510) (lf 112711552868493)) (node (lf 134702591025301) (lf 819740899323330588) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 117653516173384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 1130537662458789992) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295408787) (lf 918841538044854318) (lf 1153052359644790852) (lf 14295408787)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1130511268005314572) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 6051207674188580175886) (lf 3227907) (lf 3227907))) (node (node (lf 2080612369) (lf 1135023667417153620) (lf 1153056760912593012) (lf 2080612369)) (node (lf 1035945575395639430) (lf 131948912115752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1130494776001740822) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 8560117993903508357140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7969930278730879074340) (lf 11074117765)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556881) (lf 117659421818926) (lf 123709085556881) (lf 123709085556881)) (node (lf 61030076637231) (lf 1130534361507938372) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81605370651179753903570950) (lf 1008893184392585246) (lf 8707755016679445807160) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855654) (lf 8855355975473992138780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 1008918473160114252) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986896983) (lf 1130538762775740532) (lf 7986896983) (lf 7986896983))) (node (node (lf 10256777044238822162438) (lf 1135006073083625524) (lf 9003056051943247773766) (lf 10256777044238822162438)) (node (lf 4228309039) (lf 7896125284738862252062) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1130538755796418572) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 1153012773601722382) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044227608610) (lf 702640709391581200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302231115) (lf 1080987063388209192) (lf 5302231115) (lf 5302231115)) (node (lf 7986815079) (lf 1107970730551590934) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 6125057705276382412822) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 810727102260609040) (lf 9003074047650059616292) (lf 10134610055)) (node (lf 7583670313) (lf 711654507863588892) (lf 7583670313) (lf 7583670313)) (node (lf 1744981) (lf 12080234548) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 1107994370387132486) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187857) (lf 112163272884264) (lf 9076861034940148318264) (lf 1187857)) (node (lf 31339772813353) (lf 9298239962830412316700) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 14362001486) (lf 761939) (lf 761939)) (node (lf 7852597305) (lf 9002749775282748817420) (lf 7852597305) (lf 7852597305))) (node (node (lf 1515671) (lf 116561319460936) (lf 1153049061915164752) (lf 1515671)) (node (lf 17181409464) (lf 138549069316126) (lf 17181409464) (lf 17181409464)) (node (lf 141302345474257) (lf 972862741193359374) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178785) (lf 8707754993589701623822) (lf 3178785) (lf 3178785))) (node (node (lf 819750800901554310) (lf 8855148803294062952464) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 954857684640268332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 8707745990788493377558) (lf 3211601) (lf 3211601)))) (node (node (node (lf 42333143965709) (lf 107212853018652) (lf 9002893904764476096550) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 10469310492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 7822338321638029361206) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107210014928) (lf 1107999867945271376) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 918828892922937388) (lf 8781587035567761784900) (lf 1204243)) (node (lf 1548459) (lf 7527046288075924013086) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 138552827412566) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 9076689873965052117004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4093878285) (lf 13691805772) (lf 8781713156148537688168) (lf 4093878285)) (node (lf 97926681115943859833552900) (lf 1080959575597105192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 738675560972320788) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 9076870019049658892302) (lf 3211569) (lf 3211569))) (node (node (lf 3154485291) (lf 8855211853688846254096) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 8265105209906579554348) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 1153049058022850582) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p32092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f2305c1af074e0d8c2f886530caa411494487710ef2210c3d288170f561efc1bd8395073e182c24a90490ae6176434486c6a51306bc0ec928903ae0ac482482330bb2474c324c5870c914aa62c38650a54f1ed440c52a58472075a951c6312543161c358523986c61684231837c896f0db491c44b5896a13e425b529f80d2484294ec45509654a6e232837ca53316cc23f923a984b0dac6125289857a4a2209ec365072a04f494bd2830f750e7e2e5849d07290b662ef805d073d0b5e16b830505b14a5601a80f50d9d4a4e025819102794a462d385f88fef06b43fb5289835e4a22947c1af046e075c05e928d8ee64a2e41a873ea513170c02881d887330db41cc5287835e040415a81d9027e4a163ba928390561d32157c06307390aae15782fd05554a0629185450ac51fbe03487eea4ff052c2a484b28d77129c1cc46b5836200fc0e346398d7615e435a46358c7215dc31a527d909a1dee419877a88fb11f4285527b8c02192293cc073014d49de34686b2a4eb1a342d986b283cf0d341a781e6a4e30d2c1684f47a4e23d1a939c5750aee1922937c42124dd3d1e7a18f450dba3d1a938d2710dc61b7c7b852719eda1b847bb526f817218f47b441c1835a00ac10f81c09d9303cc07380ed1d9149b603980d6a46f01cc06946cf80e602aa365c6cb0b021b3a903c2f9246e21128e0c1752382142a2b5c347240d15a62b584ef0ad11e5641d8794a4d71b2436382cf096149a616484b0831705cc0c552678a8e158a932c0730151498e0bc81730151498603980d4a4bf06d41018024a4bb1b4473d525b8ba2191a92cc2b703b1495e1a38354a2f3006c2c850e38b9e0e4e1b28392a1a3438c36f86dd21a1438e87186e322f149561b280550729494e13a8318894b1b5436990ca88bb06cc2ee8590821b0434252845c9423494c50a869f1421494e35086a3148d494623b923a8f0320d43c0524f8be2075c926c64d10311df6420877ca4971ed43ee52498032007c06a52478da23a02922c2010489490e2008a24a483045434f8d9aa47f11ac91ec84b0fcf20ec3f34a45959e2d340cf8a44a4770dac91cc03b07111a4e2c886f30d26142a91bc8530f3920e642586e90e531ca441c52358a261be2919c36306f51ed642087b4a46313dc28483f4a45f06b40e0522d8322273a915c2450c951be637786f88df71bbc19086fa8d1f1bcc34751b186c616641d8837a8d1f1a3c28547f78506166c01781c281630efc28883d8815b02b400780b089c30d348d843e1864a185437f419982ea06621edc3db09c20f8238ec7f70eb51c2e298870a86bf06c401c85b5053a07321aec35f05f60d7238dc00b0e3a1c6a914c1b3058a0792913c59b0381455629583f8a13f0db42ea839e9ef33de484886db213d3de637186d9212d3dce7b990c3218a1b5c8644f739ee6453c36d915c9ee71b8c36c91549e93489c7bc8f730dc63d22913d2271eda1b647a152278db61b5c7a2522586da0e6a911c36b0362011c012522190861d126b5cd6f1ad6142a90fc5b7008e0e1a90ec8070f611d9e421876689531a34366439b89520e6a3b6c5d5242d1c96392876ca437009403cc17900f11fee41587faa4330db41cd521786da0e7290ac5e3048d48461b692108ebb101c395875ca427180432352118bc60e72907c5e103c948360d981e6a4170cdc0c447d78fae214c4045209823e04ac01252078402092a0c4c52f03110e861b683a0a40b0db42f183a0a3db05cc8f652038366178c0f35201865a0d6a8ffc7ad0e6b20d439a51fd865e0d6a8f5c17323d547ee42987d6a3f31ebc3a3c82b0e8d209641a8824a3ef1a34358478f8a4a0fd2397c72f0f1d47d6378870aa3e7210c3d547ef8bc607923edc8530fdd1cae39587daa3e3469440551ef8fde214c42247f78e521fca3cbc7f710261e5a8efc17323bd47b629991eb865a062a8f4c7b1100e1daa8f3c53107f5479619591c88ff31eac42187f8814b14cc05247518f1220ec3a851df8a6a477a8f1c7ab1086206a8f0c17502f203528d5ccb7235628c28efc33b0315477635083210df946b630086308e4f149421e843f0e4e46b28edc7891076212a8d6ccb7146209848d648158402091a2fec5750d9117ee2fd85750bf91c9e3888815087e10f42ac8726a3b316042c38646a3af15d42bb8646a3ab1cb442751d38bb21b22423c5d10bf51c9e65b91cf02ea066465c91b1029631f465786c10ea6315c8e186a105c2211c39388370dce47462f58ba0a39f28c40cf8b38a39b0cac1aa51c3863e470a3a9c2ef0ea5472e0da81b706314726100822ca38f1bc419c862d0e1946ce37791b2a38b015c037800f01a9470e37785210d421bf23a7c8490e9d066e068819aa38304340cc478790921e1a8dfc36f06e2142a8dec4c108a211ba8ddc27504020cc418c51b9866646de09291a0a36b09cc16051b38a421bf28d8c175029206628d7c5a70be530962d983888c9f1d94326c8410edd036e326857f0c9d036606c801701b5205621e843f18491c6638c88150ae530962928349068e28c459c819f23562ac461280a504a62f8a8d6cab5014a2f928d5c25b184d041e0838024a35305d40cd51a788aa12328d2c849108d1d5e4298756a34701ec116475386520d52052c173014a0cdc0c5472d8e5a1d4a0c4c173024e06228d0c1730311) (ReplayFast.packedGroup 6 0x4ade1b1837c83b306bc0ec52b3835e170c97252a5859e002436f86cd0d1a411a943c5ad258d3b6676c8008858b06cc16250418dae4122796c49907293b6637190169b9b06bc95247f38dbe411a3f7c4ed0fe620ec40042c5858a1fba513c5990b7a19742f8482f8bc24b3a414c6d92091208e00486df0db2411c824868d0bc21b1a3d8c6030a1504fe080813e801341041ce80088e9b0144943439f8a5612321cec5d504830db402e839c80130904024902f06ca410402c805b00ae3f1c8038f2d035e173c00485d10ba64114824823f080a127415e839e80131d348208009205e496481283a50eeb05ac81f474da05e090402d90070b9e015c79680591f8e01241b29041202e07bc24987790f4a1efc3a685d10ba641148248405093a0e5a3a6c241009240bc02c8fc700b6401c80b81ef09261de43d2882f00ae3cb411b85cf208217ec2fc85a520864adc20285ff0cb2190a344c84310450e7e0ed8689072d09068178009208209040b5903f074a0e7c812900724b206bc02a85cf0ba2174c0af8165208a41247e38f8d092e040415e813f0e9a20ac3ba823903b51e6e043823f0e62030439dc8410e751e0e41a88288edf08742ce83d525c51d163be8268848340bc1209017207e41043d88009208240fc1d29259204917360d792f88483090481742e78b52289a120c1610481001e003813a848309048038055202e07bc7e385cf05ce412424e928702ce3e32173c241200e015480b81ef1f8e124c3b788410f360ad40b38f8d0b9a409494c9047050a0b9a2e6c1672082174c120900700aa405c0f78fc709261dc442187450b9e3e349438031020212546e685cd0f0537367e38101202e117c08c8285258509061cf8241207d0e7e0049041074a4b9c8124241a02e410476c90410bae405c1cf82412082175c0d985f903c60794948834b208e15e47e38f2d202e37340b381951f1a0aac0c892b3050a2c7426a86c68483410480b82411db34ae48248ed90b4e4ba276cd0410bae17e2513c481257d1e76429879d05f1090682085d7202e09041cfd04925224ba2120d0410bae06cc80b92e70bf2078c0f29291204a169412082cb208e410c1cf8037006a3e341558ed904564acc14283d5043a2f4c5ea852b07f90e7e82085a52086411c2bd90171b9a01bc07a80c702ce3b6411580251f1a0aac10e811125660a1422b8bd48013002402e8009205e289c02d900700ae01640248f2d1f8e173c1cf52db8ba617e42bc86c8a5ab0404232803102314ace2d485a725b64092513c05b00b2401c80b92d51f8d205e2d286010cd618ca3c1d0470e7f0a1423481188cab171c20283928b9b169c34686b70d621b3413a83350549124e15a92bc8013002406f806f006a03b476c4009a0821db4004448f83661fba233c48f09e2124a135c0550b990026820826b001240ba08bc02d020211940be8116827b013c1b2849903220e5409e87b9000e20d439f80bc80133734004806f007600dc01a816b204a3e3476c903f08ca05f4513852f13910026004815f1f8d002600490070b9e015432a8ed906ca05ac0b2806d207e3e3424c8101005205f41ca87b710861d1408b845f08ce119482390250b4e0e261b583888cab03d4796839f83221952004c5fb06ca06cc2eb922903ca17e49488fc705620b1c2c985a5208e014c82490430d16172c24e839f0f6e1eec421882b102e1d3409f80092566412a135c26b0b261e0a97bc39325eb030494587b88f07405c2fc85d70ba6401c82482b725ea1e0a135d01704d64bd47e3452f8a5e061a974c6d5208d09ae80b813504d6401c96ac2b50f051ec62e992d48f07401c80b837b83de4bac5c6426ba05e4ba476c92e7204a00b42eb81b303c608cc1b285fb0bf2194c2d2904307aa0dec3d888070f06087413552efa5d62862974d017205e4ba497781ef200d4bbe81792e90bae06cc0f181e5069600d480b8dcd00de17e407a85a71e5a411c9778fc7059e1b5482452ef826a06440ca875305ca2c62974d01725d24bbc97b8fc6a5f3075c136877d8efa1dba97bd01725eb058481f86db0dc2412482385d30d1a1b24979c1510d8d4bc617f8244a5df401c2e78055202e0d9496f82b520924af42e987790f4a1efc1ca849525db17e42bc86c6a5d70d1416882fd06a94ba60d985d703ca4ba47e382cf2092058436d903ea5d3175c0d981e503c60d2c09a8dcd13d603d4796819503222bb2973c5d724b11d264208748a5cb0ad40ec52d986d64b62241c29f09061ada2e6d2b10d1206bc2e652e38bfe185a970c5830b0a009296fc365057a0e7c95e86898d121ef296cc04125b14b762e7836505620b2495e8fc70ef212643d287bf07294b6e2349046a5b30fbc1c345739086205c2b952d78366079292cc5a90bf117362e69258a5ab1b6c82452d38c0218ca968c2390c854b3e16381e4a59b19ac2e8864aa59719ac90952bf86d64afa964c66b0c954a86950862ea58f1a3438186b0a58b082418c52c3a08e4b0634686c6a57f01141c452b38ae619c495952bd835e173c0ec52bb8bae48a2957d2af07294ae616784ab0d954ade822867120954ad611980dca56717fc82252b186ca172c24b8394a55f125436552ad801a00742d9847f07114aae8f987b6a51306bc15a81f302764a140ec4689900e1dda32ac16b02ca40fc7c684990202)) (q (ReplayFast.packedGroup 6 0x4b8e79883ab1e554b7e79883b11e514b762e086670726492e9258438a51b3cbc1da8f308187013411b81d7251a030a96cc3d123614b3e1d583a320514b1e3ba8f2f20124b0e2e78237257b4774820526b87920f441e99023206a41462d7838695570b7402c800924320584828926b15564aee94d85fa9557486455592bb08023cbc2a88b9d195a07bc24b8f25059e3cda95dc2dd1e56100c81b835d256719c42fd4aab85ba32845cb855103de40242eb81e325ae0d1c0a4835516620cb40d08aaaa4d700249358c9f172e46ec16792af03f6413424b905aa55f07ec81952a98aa22e72953c1fb2099210e16e82ab1f163b5c4219038a0a301bc06f80091066210407e904525ce214e420883320a21dd41d48f2f2012214c8275051a00a3cac81a81ef046e013433285cd0b7649623cdc79b200a3cac7c58ed7206e0134038817d005208fc20192a68f371dd41d48f331e5e40247c78edb20a201c40be80290f354a9e06080870e661cf2944c08b004949ae944926aa54b480c2e7823723b94a8e8ec8ed8a5371c4c1ae52978a8e46a2947c3890b663cd2944c40125033cbc3718f30a4d740c43719032a49f03bc512926b08023cbc78e924f1d8949ae8188ed71f16493e2a8817d14562724916c529030d03be07480ef1d893cce20083ff1e6520ce419903107564132913c4f9091947763df877903ad46ee0fd81ef2015214e0f785cf046e19942e648498bba078a421c17d050a2a3a420c84120620e8c8134841875e0ea4811483b8cce40ca41ac747001520ce1da83a9206520ae2f0926a9047170c9444813809a4a3a408c5c31045079e0ba81e6890b1764242437d86d60df23b7c6590edd201e02a92de8927015424944a58da21292402c1ad244d0f8637783e08163104405847018dde1c020dfc1ad037d06f60d681bc838706b40e1418382de060a1bcc36306f10dfe1b1837e832705c40c941db835e076a0eac1af03a90e561b2839483af06bc0eb419b869e066a401c6ef23b91bf637786fc87230d941c8439786ca0e5a37fc6ef0dfd1e9e1d991ba8f331e9c3cc47558f4e1d523d0c8130f41200640988108fd7204c3f547d390261f4a3e4c8130f911c8e40387228f7b201c3de4739900e1ce23e8c8330fa11f1e41987c68f8b20ec3e2478990761e223cfc8490f3d1c8642487208f9b21243e647fd90a61ff23c8c8530f211d8e41587628fc320d43f04761906a1d82399c8430e651c5e420871689db200427647ff900613b23fec7fd09d91e8640284ec8f3f1ffc27642f98f420be2390c79f05f1002e390800a8e3f1c7c00547178e2e002a391c7230015489638185ad2545487e2c38630a407173c02a8401072514be0b9852ea38f176c1cc4655809e19528d9c4d32501438e02a92bc85b30db416c42af86da0aba0e0c59f038104361b8810ca0830154871470b8de21c2a3fbc1f90fed40fe1a391cc80cf019c912411182ee044234cc6f30d3108360da820c83c706cc0f141e1836607821e3c36f078d06160b98184830f05cc0c3418d82e606320e7c1b1039d07360d881cc839306c40e441cb8362072a0efc1b303bd0e161b5838487170dac1c546078dea181a384c6f10e111c1e378870684ff06dc13f41c78362071a0cbc175032d06760ba819c832b05d40ca470d8de21c32817c32723650e1e1b5838687070dac1c142cf80ca0b3a80bc0652575401e03492029f8f0dac90f48298a62471a3bac04f00aa3c921bec3e9070d04fe22a84ae80130024817813f00aa401c1be815f0eea405a1cdc141004900261be805906da00241cd903e84631cec3d4422b84560bfc118437d90520df402d8fc700a64844817482986fa016c908813e86fb3f1c803882906f91e8e27682f90f462012414c051027e05ac81f800980ba485c00485df20810df6004901706fa3f1c80390170012014409f86bb1051483e073922ca37700c494d482383e2208a825c05d2093176c90b46bb86da1aea823c6010c5d1dd600486e30eea40fa822c5af25b13e361a591ba84db1e0413647a390261e8a3f9c191017d04fe8178009027e40fc1d686e30dae1b7480b9049208e1e943469007208a07c496e413f82ce04fa3d2c05b105d1de63d287788eeb1b6482485e109564a920f2c4f1095d04fe004902f1f1a07943f990070eea0eb436b86dd2092411c346904500120eb42e0836505620b247e38499027e4a5c1ca50458012474c82281af0b820d940f8823903ae1de43d287bf255d410e0be8086a04b176495491d28eeb1dd40f24ed98bb21b1a411c1af04721974927481fa49a17c23f9c1e50012016c4179049258605ac0f247ab8f724a2c06141e583ca3b621bec6e3207d079680b8009205e07941d3902525321fca0f2c1e502c23f1a167c1b3059e483a0f2d0171f1a40bc1be900700b607921bec00903e60df20f2cf8d202e00240fd837d200e1b648248009202e06cc2f081e510460b3426a86df06aa1d4c823832f0c71079e0d981e70329182e95385f086fb00242e0836525be4acc36f90490ee21de482388430f4a4a643d5881f204a1664018860b06fa410c22f928720954b0e36b903e905f06cc41746bb8bbe1aea95fc80b0fcb21243f2529b86c6166494d4f2d86ca3cb295cc5e1058e12a276cced9207d192603492048217042c28544858c921b1a23ec48508f9) (ReplayFast.packedGroup 6 0x276421dc349032906a62958833006a01bc04781a9004908c62c288b72522489c0cb41a988ae044424682fd060a09f413b85fb0d661c3c1ad40efa376406c0f8900280172aac004800b0462059c07781a908763b147948f1d07a205f407e8a23139214cc0c3443b9556002c1188167001203bc0d480e5087615bc76b840112b115be0048aab001608c40b381a901de039438d83630876012c038802d07a225642008f8b2666040404387310e6a1c5c3d6856f246525664ad8a2512ba01b4035921a8e8311a464c471b81de10ec0258ed51f12408c0388101005206441b28401017e1cf44ac871a88773b3c7e28fc318a201c401683d10802013c04387310e6a1ed43d6924e835303bc0d492df13f64c420d4c0e505b2012c21d83a308023b547c48071005205f40c880bf0e7a1d043998763010e108c0d4443b8096408c76b9333005a0f440388191010e1cc439b873b0ec602fc20b81a885b33f141d18fc28463002c5558009108208c47628f291e3e3cbc16c8f2b00a6126421d8f3100122104514443b805a170496c92ab07290b6602e909f05b23cc2118c23113f600240058841155610ec8188fc90802064464f8b31093a065482a834d0d9510ee00480ef046227ec0058841155610ec7c39315032220ec81b932f256615a241dcca1266a2cc221dc0091d9e3f147e1855108020f446508c970a4a0fd421ac4fb0ac508c607280090016210455580ef086a012c81d8037087610047c382308877408c8198ed7262a49ac01692d90f5a1f8441d843aa0770024555800b108203940778435009640ec8189027209a3b6c7c78365080200b496c807102022564987503b9f0e408c8198ed71f1600b496c91f9022d3e1e2008499193d2cde24c849b207510d67678fc91f963f147e1855108020f4401692d9086a1fce3f087ac8463409c8268edb0fe600b411892d8908706442a88b369083210402e909f1f0e409c1d8904c801700ec00588431d8a4a3c0b3816b25323c747938f35055605f41428a8f0a5e061c2998384a51f2aac421800b00123cbc9478f3114533cbc5558f1f13f63cac24c800901de03f4514528f9e3e00ec16c8f2b00a612642e083950f761fec2a8922d89a21b7422f928e85b30b6436b8f369087002c01d8009245a27ec998816702d64a64077933710854cc691689fb001600249988569256640dc99c533788024cda916c00b00760dac555800901ca48b40b3816b253203bc1558843080228944ad8c5300d63e1490dd21b265b0644598521b832e13e490d4f859f0a3f041428fcc98a34cb4767484385563b5c80a8f8b207249ac4218285030e14cc6285325870e0e142d9848ca54f4a9c80c522d81ca002c5558009264a0594998922d266a4ce42008fc52666064452f5339801203bc99bc0fd14494cd62a38196a6673b5c0be8f8aa6630024077800b265f03f498c532d82fa3e123f9cedb1f9201c43f9532b820200a4038871aa64b002407780e5001603f40048a2508024c7e81990310dc6405298cca2b24864c562a89030a07b406482681f3201140de2018401206d27162438c2481cb017490c400b8076002400585a90712039476289fb1e560ea4797816702d64a6478e852f055603bc7938f3502fa0a1407e89c493f7017484f40e58076002c2d48389070e14ac5558009264a01ac02e805b01ca059c0b5929909b203bc2fd92590ba2174c98a9317032a065c1a784fb07f218a433b903d080227b44fd8251140d0396992805b00ba01ac01d800b0b520e241c3852b07922aac072879b8ba24962072c009264e002498c80e50f3606440b289df2656499c4f6841713e14c6676b83a91db5486e0ca8197060a0c1c27d811124354c5e4ec841713b94c5616b82ab262e4c6498f931508022872995d32926260ea40f79008a63f3b5c7c5903720720394201931e93bf00244ec8419082e100c20089df13ba40dc3388568a65340541d49018a64f3f241d48fc480172aac004932500ba016c00592e2a64b00ec07e806ea51b3cc4946816b25323c9c36f8f34a64740cc82c8f9108020a1458d5321878601e298ecdc91b96142a805cfcb07563f12005c83302d64b940b3931d06ca0eac0278fcb1dba402c7c882b5020206440388029035e04ec941800aa63f0a14507531d906640cc972929926371b7c81c531983223efa98bc1911f814c5615a82b71f9d4b3e3918776a49f48cc2b6839295574c5402c92cf213e2aac01b8035249e002298ac059259e427c555803b001205844205313a00a07bc80a53119e560e8c794530f8e2e1ea2986d2af20294c2e81981f120094b3e9848009155600ec01a92cf006e493e0b0806d249d4b3e02c92cea613016490c5307a3c64be2926d24d25f14b3e90c901fa59e40cc1d890229f0f0ed41d79028955701640048aab24323e1c037816101be057c80c8f27202a15441d48401194215a4959901f0caa4bee2fd87b90ca64bea7c3c05924322aac004806f02c2037c0af815910664064793901b202a3e1c2a8804f0b8210041c987b70f7247cc3f087a7087210d480986610792414480e5305a5f21664018881b23e64ada981d0331e56401441d85c325fa193440c85f125f21654811904520694c069259040a5ff17041c952fd809a08dc2e181d6a5f71f8421c52f98b3217c2974c5db07414b9680d83ab2029))) (q (q (ReplayFast.packedGroup 6 0x1efc94187790926437c0b28aab1f753f3e24c83951f9e0e948b1911d0b520df280fc5cf075a07c48ee8394a0373e1c78b900b806a402602b806e9f9f12641d483949f0f45dc7c38fcf1ef9400e2d1922f23d24ada7e7c05700f601bc01d8039223a418411582191e5203b44fb4f2987660e9479491809f9b46048518fc98bae16ac7c6d2d703c607347c681ca9f8716dc0e64f87816610ec7c34fc186560d547c5c30704593e1e07190010322278a7c2c5b703953cde01c81c69e6b41248c74f3180620d8c080883525a93cbe1ce91469e5b01740374f298eda451a793c4950e9a4002792c03b00dd3c7e371918097230b7416b82b517213c7609283330a664682767c0330b3617c440d91f30ece48cc91783c9041e4a52762c6e321bd15be2e1856e87fb1b748c943f787ee13cc1fe4a298b9e015411c83ff25792126121884893af275c24c8a28995b4c1c16c4ca180a63cb2302c2ed06a90836111860504190d5e1a28356993300b41e88c55886e1f7c3ee91f30f6a493a32ac04f0caa08f497a4c538bc2078a628c11100492d260c8849d1691121e243838a989715fc317420d80ea083259bcb371f89304e1e587fc892707bc2494b9b86920d6a3f9c7f305b12cd62ce8071005a087404491ff24652cce27c848a966317449654b298cd617d2578c5330d992aae080929293930f3c8d8495b806203a403883d12085210e2d285f490830bfc0c547ab8a46122a3a5c04d254915be97e866724990dee29283f285b300b496c42c38b424ada142c23703ad075601d85a9070d030e07580c28277174c2fc400b9556002409d81d502ce05ac16c8f1d1e4e002c035837b0ff60b0c79885d72522078c96b82ab1e6a0d2c1428b1925760d5462a832d03422a3a161c37b1e4e3c7c0fd866717360b0c36c8b9f02724a6c79b8b8d173a0b340d08355065a29ca1bdcf271e3e3c9415a837a8017075416c8aab0276002c01a883302d63c9c78f80091e4a0ad407992ee85b307540b5816701ca04ec0058aab00120b643a584010f56175c2b79291265a0aac7c28c528f570024200895b032210ec598474b9f8a3e2c80a819105864c4c2eb856f25220aac81c828516310b660b5800905b210043d5805b0e964cb43fdc195069a0d3c0ef474b8e9600223d5c00902d603bc42046cd865a468216ccfc503224c34161c43b15d9075607282c31e562aac78f8f2f0932075409d80090aa232b42b48c9f25663cca161c1d501ca04ec555800905b215bc36681650f4a0b0c20087ab139241540c8849d16691eae4eb8c9e8d9b00243668401265a00247e4855125763282366c0091f8a4aec42142d9955604ec07282d901be075400487fb02ca0b0c200804f0d9a27248048191240608dc3d549c99f0e0022366c4011f923efc2a892fb24050b0e7e28f8b139206442e9929124b217e42339039204615e423486cd16660b0c0ca47fb80121fec2008af1203240240f792c695e300243fd84011f0e256e0278fc11f7e07bc96147fb9f8a4c549898191173a4cd457641d581ca04ec0058035155600240ea895b1e3e3cc47978f2b0b82126402983950f761fec2a8922d09a23ca423186d70dc63cd479b92b91e4d256e0ea80e502762aac004895b0f4a27242008c9f13ae3e1c514c49d20a9275e7e484971f9d27267e29031262a2cdc0c88cad266a2cd2421c8432061256e004874b263e10047c392a7172d1d2e7e28fc11f9610040fd8b9683ab039409d800b006a2aac00481d502ca1d2c78f8f1d1e623c947978f2b0b86015424c8551072a1edc3dd91f30ff61e9c9168f288e97039409d800b155600244ad840110821d2c7c381a88e971d2c7df495ba6164c0a3a5c04d1f8a3f2c0f892c285b300243a580e903224c6499a82d883ab07549408f2683ab039409d800b155600240ea8841a6061e6e2008b968e973f14074924285b303a44eb41d5a61a40f48dd8f871f8106a682681f1201104ee5558009035221040b3816b01ca407c98882d9009606444e481d500b6175c2b792d725220ac4155879b0802408c7c59039020200c4142846902760464910874a8f372bc41728b1a83ab21040b5816701ca272416c93110322012c80f895b0f3610040ea8f8a8f37407c3cd85d325d91e6e4e482d92622064416b879b032e4cd427c84ef13bf124426d495ba52217442e9903705ae256a4e4d0150746404a4adc43b0f372ca41718af083ab401408082b5262604ec11b928503a906a6555800903523c7c4e492e31e560ea4797816702d64a649738f1d1e4e3cd41558f25050a0ad43cd8f3312b5272602e909f2519214e6178139182520ce02d806e8e37174c96041a9801641141b58035001203940d4816702ca20cc99480e90b520e241c3811f0e3601ac04788530366009238dc00915564c9c0c880e9106610ec4ef456f80b6175c0f341a9801600d45558009035205ac94c856f0b520e2492884d90e35256e62582d7116f174c92c471b8b521c6c01a838706d622dc035808f0bf21614012895982220bf41828354916f0644074843b262d1c6e7e08fcd0daa17e42e98fce8adf06a494c8aab001203940b582ab25ca402c0c8843b26460eac98d42318366177496b802504f204420d4c0e500160dac01a8aab001220cc99380e9032216a41c4838703521e6c81b41a98a5620cc11881a900d6) (ReplayFast.packedGroup 6 0x451c1d3808680cf019c94f90a2810f46048cb80bf03b2458c2b086df23264a6488e81fb0ada021c07c87a284db182c1c940879efa46048cb80bf03b2458c2b086df23264a6488e873903f615b43d180df01f63c5c016807104da11141e492330f5a1cd4043817d0ec109b632986750be2463c40e823d04d91e8e05f873902ce111c2268fbb0792194c018826fa466478c2f84067a302019c8cb80bf03b2458c2b086df23264a6488e873903f6037c07d80f91e2e3df401692fd0ee217348f986530bd248cc1e4844480cf46048cb80bf03b2458c2b086df23264a6488e873902ce3eec0339147074e0154408918f0cea1132033c0bf03f615b40338f2701c907660fd80bf0dbe464c94c911d0ada0ec43338cad1e2e00d497c881d0f021e8c83085b503b2428c02d806f0396037c107826e83b307ec05f86df23264a6488e856d0762199c97c88190c9a07640b090008f4715b40fd80bf0dbe464c94c911d0762199c97c881b0ece1fdc3b0c1671f7515b62b691810b7a17043b0456d8b761de48b1856d03ea17e42d590608ef317ec33e91968adb15b485185cf0b921d868a3904b231d15b605f85bb0ada0b747588ead00b64b9c2a7911d02ce4a4483080331f760aac8c98761050611a45c1876b170a0e8c90e914706fe481421184d3170d1d8e0158219245d1d8601882830385076602882b503b11ce605f85990b2e447494c91928e6f1f9c27642358b6a073209ec4ef096502fe09e805d017e418401c8235039a124e2ba9216846b04f402e873723021eec05f9061007208d42498739173e485c2f185db2146463c340823901f62ddc3a4857503951d2619891c88e7307ec0f890df21460bac2474737873a04f211ac13d00ba2aac09e805d017e418401c836d092645dc1d983b5223a458c2db838901f607340e5812d066203941168455061a497c0d3c145022104f60d38235228e02fc83080390926037c8bb8eb11d5a16ac0e683310a9e428c2e78055027a0e941d4911d22c63f1c07c80fb088210fc7be8f17239217dc11b80710ba2463c20280c118624a2c26187b9072d04f605f9061046a00e42d581cd0662124c09e8f7d01ea08b41838752827b451c7568eb1017e41842a790a30b9e08d401c85ab039a0cc424980df22ee08dc39b916301f647245bb813d03de407c80047379d5a3ac405f90610a9e428c2d591470926037c8bb84010aa24c04329865f0bee17448c7454f8072016c7e443fd8b56072a11ac0bf20c200e48bb81cb0b5616d41fe9180834f460405f906122ee1b748c986e306be437a0c0c767103617c205fd177092602fc07c916301ea06e41158f17043206048a383a9034e40047628b628303015c824876d22c6463c32f91810d020ed45f140bf8926037c0c0900100b23b1411a916301f63c5c0158219017e451c3b691810f76201421cc769037b1e0413740bf9efa124c11a916301f63c5c0388219005606e411580bf0302400476280df22ee10e48c081d50792022439c876b206e06f221cc3ad16c508d60c090011d8a3df48bb855100b208d4026804f214648448a3423580b208d420084031e6a451a11ac05922ee08d48c0876d228e0ea45cb42358926037c8bb83b50cce4b7421c91470fba193497e87be83033df48bb818122c608d48c0823b0a9e0ea4797454f8aa2064409a883a8477100479742358926037c7be804b0302458c8bb8551032204d41da8235228e017441d84031e6908d620092dc834f04d48bb9147096a12641d48be0830304d47be81b90926037c07d8f17045608640c881051f76059486f81f508762b92082c19100e20864015817d010a1cdc3b181a6817f06b42499177223a1de480080bf03ee07a40fa91812146437c2eb810501f203ec7be8f1702ca4a4402580711f76464c1438f30820b1de48009177223a02fc0f490a300b607dc8c085d725ae0ac40f1823303ea437c01985a30372124c8b183af020a3df407a8f1704560fdc0bfc21907a22f72082d177075e124c06f8191000e1ea481e81651f75001e025873b0e92001c05e40bfa23a45dc249806b1e5244748bb80bf1f76119424980332006086478b80fb22c6041495440bf82ca02fa082d11d22ee3eec2328b990a46122c081c4f90ac502fe3bc9001223a00cc2d18363035a124c06f91771d563abc78f916301f203ec7be8f17009601c40c88219245e1d943b4873b0e2e1cd43b080bf017a04140818085011206ac1df823b046a06040bf854f0f453c7e8bb90df223a0ebc2a88b9d25763c7a3bcd11d092645dc76287791e2e03ec8b183af02be437c81c80330b4640f414187b30e4a070a3bccec500b200cc2d19177043248bc3b5921d20763ca48bb4493a2ee124c3bc91471f0e406c8308fcf004e00ec01b8035223a3eec78b83a508ca0864801503d88ca4ada81bc15902be40da81dd2b708ca40e60ac8fbaa06f437c1418fbaa03f057c86f501b80723f3e2498fcd80b201ba7c3c0591d623ab476290610072057c86f81fb03de3f32762c1f703d207d48c090a3202e437a555c76d23011de6249877922ed1efe85182c51d891de60af90df0ef23c7a2e6c04d046e170c2e647bb8cba3cd23bcc0590ed9124e7c38f17006a124c79691468927400480d8f7d1f0e3c5c01a9177092620cc85144938932012c01a82370b9e407c8c08fcf0f76)) (q (ReplayFast.packedGroup 6 0xa341398c7ca51b089c941c5b1039949ae9358cb30342493455a526b8656149c38891f524a2189c61391cf996e09645d051ab865649ac8e785270e2247d492886272355473e93592830656473c55a81890a524684089812506563cbc63e8c5704e632ac65c86a5064214641709285851a1e2442586fca5071c4c65b92819462098c5d0526b9966068c51852518656463a927c4550961493604d91dea48731dc0d08a9aa45b1a6c15442bf83a60afa914c56900ef110c03b447d8a4211f2913c06b01b948863a9812d060a0aa290dc3bf0811480e21a83f8a3ff04b415451e38bd61b9a8eec061004946de2bc901ea36311242b4514780ae0372800c84f1002154a7e7c6291e6b027c11644e18a32200a227cab5077b026c7be41318a8e138203bc3bd192604c41958077089e0d6c3888d06889f113c03b843f081a0cf41a3834919a6341c65b8ce316ba311c1df87111f9d113e03b85271a0d01de098832b077a01dc286855f0a4614a41ae835b05ba0c1c2278c7115c2324c679847d84e611e619086a5022a0a343c687890e5a212c0c1870100f61824116444f80ee157c8cb40778dee04c419583bd087e103481c847d1e6a40042b08559089e31c46698ae11926338c5ae832104e6200c17086a1077e0d24425884d252e1e243e880f700ee0a3423c8113022a119c679444f82e23cd43778c7119a62b846498ce3064209cc40183bf0a860b843508845109621343fe87890fa2113c1468479022604542458cf2a00304c419583bd087e10348c78b9b06b60cf46698cb71926338c6238b5d077e3f3e05d875d156233f23aec54302720e3c3ae81929f771694317857f0be53cd628e8521157d335e8d2880288fb465c8008131065640e4206843f0ac2156423e8ce3077e14745708cf3196e0dd4266869f205e212c42687e70fa211d423c83d902261a3a23ecce3077e147419590390dde2b840b7832708fa1a6c8178845109a1f4423c812d0916113c22a87fd0a7e33f223ec3bf0a3a335c7e384790fa2213437f8609045608a4046830d06260c5410283c708fa0ab266bc12d08cd11e61b984790c120f5a23cc3731f8e0f6403d822a826310fc206847923621c442af8d070262334a5f9c5190d3e1bf2098c3290a3a2fcc0988c0b07c221343e88ce30c2a14741df8fce97e746dc5f983bf18163eec65b4bf397e6335c79a8615064a451a8ddc69f205d04c609891a0a36311e48cbc2ef06b92b7e30a8adea28f147434f8701109a1f441ee83db077e0dd46514ab18a8a135c2b24479877a324c21f83bd228e149c388832f0e1247d42d686330b0e180c2bf86f10d6e1b245588ce3196e33f41cc86c108f1464e3f3846aa31f0d1c1ad4479871e397c23c85552303131c89c5177868e092a23cc56508f2142a8a3c43f228e334a8b1c5290d99451e6838ce3181631c419286150a3a0efc20691470d421c0442687d11f9f3f3c1ee5147864a185428e840d0a520cb40c5807b07ba1f4442686a10e012ac62a28ab0a19b0c7428b808319f704540c14cb589b2148c2b24ab189a615921dec3bd0ac2428a1dec40d087e0d142fd883b21461c442af855905da0d5417e830106060cac1968cd3077a18d46838c0b0c2a43348b581fb156203ec7864ab1810629ea1dec635077a2ac465a84c7099a33ec678815108aa12c416a911d8bbe0902558cc0b0a3a18541f087d315610ef61de83bf0a16328c26384cd19ba115466b4ab187ba0f5c0418ab1152a0ecc53d82e521a91f4e3e9884ea1bf212c39486eca1470bb41ae509f9eda06447f95061878e142a821c61507c2020c81dc84d0fa20f7281cc09b031540de65b85ef178d1a3e0be8fa280ef40dc116822b00ee08142da8313078e1a3c35950378b5a1acc80fc5870c5d406e02181c6a00310fc6694fcf81062b827e4cb050106299a7ddc6150a3a0f8442687d107ba0f5c0418375159d3e1e2d581c89efb14a48f54f3597e633040418ac89e6314a40c54f2f868a0bb41ac47638b461d8a794c5ab1e4f00e40e5410780be041a78fc5cf03ad11ce3fe87e308e53c5e084827e9d8b083c1324eb18b86166c33385f09d5f018c82442c388d20b0a3ffc72b0ffd212603088489d5b161c35b4eab865a0d526e6c03f03952f8611b82648f7f16dc3df479785821e5c251476180861d825cfc69104fd001e0c88006973301949144b87808616d415181cc95571fc424f49ed80820e124e2c59b0ec520ee1a287528fef1e0413447bf808e0e223ddc5b706f909b62de865b07fe09b23d1c04513890df6020837c8b9317246e647618b5615b614d81cc8a9f168c91943c18782181a11dc27505a902fe2f181e2810f199c1d585f080cf02fc033816b21bd019e043806705ba4aea061c3a30e95021e3dd8067010e458c05f87611efa08ec3d1856d05ba3ac4756816120020644035816701863eec851854f0bae079c830929105060aac57447bb80ce021c8b187611efa08ec07589ed0f47019c7588ead03ea07bc830854f21451d8602b8761006a1de607a806e8ec33c5c0439163017e059c3b09061045607d410c8b6316ce105c5b647619e2e3eec0be806705ba02fc7588ead0072153c2d58161039a072c851900105ae0cc40f782b5030a29c239cc03900dd182e33985fa83b319cc2f940878ef2019e05f91810dbe464c94c911d00ce) (ReplayFast.packedGroup 6 0xfec9a8935b26964d629aec1cb036215ec012535b82ee05e447f890100494d669ac83d3079e34729accd2507aa38b29abc17702f24d5646688cf00494d461898177061205e40ba824511e64d4c012890311424d4447f535382ea241448088a526a302ec6a883d51a114d369a681f703e237029a6cdd103d237da6bcc301062608b40bc817706d600942be850909ee0e1c6bc83f8921306844844d7982f205dc1b5802502ea2284481858b0b0a0c249a5931f0c9623cc33a80bb1af14d2e07c91e0a68b0c04189822d122a14240bb84f702f234c46fd934b004a06c42be85851baa07a49a88e39242e39541c383f9269a1dc43b389c526894d466fd81b11baa07a469885850ec61d94326934d242e39529a6c17902ea173c02a934ca6970c04189822d122a37ec698817902ea0dac1b68e391caa00b42e780552696375410c85a303d248bc3b2864d269b0a140eb92b51acd391607c80d2922b14240bb84f702f206cc012836b0af60fec48a8d311c8a072c6ea4e4586d638e42bd85dd043224041e88e6f1c8a4d160ec8e949c8b0db472a836b268a38e248ac4f70a120dac1fd836d269a086c2cf89011c8a34746908033122a34b433185c1074e06060fb81811009245627b850906d60fec10d89011c8a34741e78d250bba0c0448a4e4584360dac2ee830109ee0f541e98e2d1c8a38d448ac673121e183c48a91af0e19391610d836b0cc6243c33a8e44a69b15ec1b5934d043a24041ea81cb1b894d360e58d10a68f0c04189822d1a624d1c69a8d310b2a0c04189822d02ee0c240bc8d15048e08e4479821b1a2206c491180251a3a0db46908055074e2042479c17702f223cc4788024a68f05dc0bc81b3004a0dac68e934d268e4d3e10d8d10a69b05e40bb81b3007200949a5c57b03954d1e1b68d21268b0e9c47e46458c8a485a993c5af0b5a122298fc1b50366091298bd1df007a2862989c20704951aae1b5836f07e51a9e35386ab0b214c362c085750d6d4c2e1a6814903294b8e2a4814b032d1cae203872b0fe94b4e2a4814b033105561a681550329490e31283faa3b719bc9694b8d86761c22559c51d20764b92517c53525c5286629a8a188523476c148424d8a6a28ba124c24d060e0922297c1270a5d2aa6199932687c3144480083e0951f18941f94a838a5246e2517c12514330cec8d04a0d8676477c1f5870a93ef02740c347978a8a135c2b1444f9672113c9898ab3171a0c6c196832f065232dc389930d05ba0bb498b8a2f248628343cb86a10ad210f4541819f13ee28645478a2295072a0c54d8aa9151f06ec139930b25c91e5e50682dd0f2e067c5184a0d951e067c5065317888631ea988c6a10d4632a2986cb39089e4c4c65b929b1565490e4f5819f14e531ee0b585688f0b1e443c24c758a4e4c5a3cbc79715352e365d0844f16724c4c5598cb70e26463c9864ab3a63e4d1c5f28ab3068e4d120f0c5e103c12ace30283550ea60b7462b8cb30342068c18e8ab3269628649218c7b171a4bbc28981bb18ea1bf430a884b109a1e243bd9310a6970684559831d04e64d2c14581bb17414d2e3c4884b19724d26289880295671a843518ab3031232a29a3cbe5196e1c3c197918f268b309c1288ba0a6871a94146534188b6044298fc32d263d289620e8a24a67f00dc037533d865e1c447974a2f945e067c559533b865e47d2989c44f26262f9299cc32905de0d6299bc06103bd4cce7fc81911ee949c6938884aa6631c541ae532fa5961bb2996c78905154ca618e81bb05ca0a42993c12503094c8e2d881caa63f2ad40d08cb2a6370d1c3a9485186464334352875510a24b9298cc7110e1247d4756c5ad1d5a18ca98bc71123e94c5628e86fea627097c5d0531185220a2c08982f5030a01ec110530780f64c1a987c5b103914c365f28251184d4c2e8ed828aa60f044c0c2530384e60b841455301865a0d6297dc50f0996154a97ac1c90b6a16c438652ef813a47b2976c4cb08dd4b9e0dd828aa5cb185428e8700a5c70cec8fa52df8a3a0f8296ec33b0311084617a821105154b661df83dca5971cbc41f52718fce11ba0eec1dd24e1186631186190b21113e2278b388c0b0d1430252c78aa64b0e400883ca57b0cdc04d81850236048c035925f08f14ae621f85250ac54ace04b808d00491e5e139879687970f2c23552ab8b5e0e22557c7a1109d2ab639787ec8eb709cc352875a8f2f0d0425d84d709b22abc556854102721b042288796a5531f4c1eb52a7877e0f5a942c5eb0dd51e56139875b86424a12160c3410a8204e4360819305821e543ad52938b660e1a947c16523414a0e22b8110a4d71fb43978290a39f1d543f651ab888615a223cc09b030a08b411381232505113e8d5832b02e249ac65c92931966113c29091cf05ba0bb41778c7d18ae2e841a08273251e49441ad8c27060e11e465584d90ad232942218cb70bf6036c2f5863d230d4a3e1778c570d420bb463e827317420b7429083270dde0cac38991c3196e211442585eb0f3a1e2439486e70dda07f4947828b0d8212ec23c8113037232bc6558229044e115429190450915473e81f8c272536473a952c5430176064a949d26b19720cac0d08513156a062404d8cab030a044c0928c5706421a9437e884b0f124a3c1aa8307068a089c63e81b904e60a3a947c2dd05da)))) (q (q (q (ReplayFast.packedGroup 6 0xc241898817048a142448a83011b0e089c446802709ee248448e83f51a720f449b380f11b821dd46a485cf080201c411b92f6923b0c241898245124205dc0bc803b25c200942c5891d0ca24d82490c17702f20e8c69c803b25c200942c58d3525924d84478892104323cca69ccdc51aa2379c10c8401046e2f2a40bc91506020c4c6c38227111a009c40b891f165234e454083ab1d630e8c71a4d3982ee05e401d8025150234d6180830f07560ea49558dd11d0e11fc24082191d3a3654156828711e92ca601385a5268a2ca248fc31306124d9240bc38d02ee0c0418781791a2a34440f48817246200ec012891f1a5a2a041d48d2905ce4a645988d0d1a720ab464c82871261247e0f485cf00aa05e40ba83ab123e3ac240bc8171a3a249e2d7803b070d205e2e7805502f205d41d18a291a6a205c696866725f2247e40c864d256a075a48ac3010626361c113888d004e142418484f706d600542bd858907ea18cc48f8d1d1a2a24541d18a291a6a19b41ad491f923e0c041898d87044e009c28484f706d60fd400a888d06124d741238817269a4d5c49389238432371248fc58906020c4c6c38227004e15ec28484f706d60fd43198653111a0c241229377123e4d8440b934d124637dc6f385c1075632b2491c5cf046e35441d18d6303e232b248fc91f12460f442008d50a6ef34546848401046e248a6c3c88d02f205dc911850909ee0fd40d88039004a4d5401381751b0e391468e4d8782f205dc0d88039004a4b8491185b1124e379c01c817326ee073414d8d8702fa21fc0f885f91c694dde180830906a94d561b6830102e60c246908e2707a2221c0be8d8b02ca0d5273dc1b100720092446cdef1a4a05dc0b984f70a0a05e49aa81f103d207bc73580091c2606c491180390ec20d7c0128e2d1b1e39ec248846902fa22329aac02706124d542d8803926eb1d4c0e653559a4a0c4c0bb830102f2089c004821926aa05cc01b8d8f26e705f45364e838cda3a0a9b8c3a7089d32669b88d20800b0e8c016843719321f7c002873301114dc61ff8d34a6df38f46a888491bcd4db632f83ff086d4dae1138634a6d304ec259417f9bde379c0bf8dc0a6cf08645ee5365848e4d7290ac313061205e40ba80dd242a0aba32ac07101c6101432a53638bba191a4e2c1f713890b1e16386c8a6b701b44df53598b5e4d4e1f38386924f0f444935347a4b24b860bb817925c14d16189830902f205d42e885d7048e0372722c3a3089d2f5633c85fa966b009c325c5a50bf1009e3258301062608b428484f7004e34c401d83fb1c7200e49a78bd51caa2cd46b3934b1cde0f441d18bdc966b00dc6cc817301c62cd25ead049004e192c01c8dd5269e00ec71c8d311d462f543b18a810ed21e043b68e9507621974737935b2696359a6c1c0ed02092f56189830903d207dc6fd8e950bae078c157824a950305d422741c180e2038c044402786020c4c116864b0382009c10e8173007600dc5408d8701da2cd60be806d13812a0627b850900760fec01b8039043a0f544128d7f1502363c3328bed16ca2f740f483a31b06362c2ee864503c52a061ea84f70a120fec8248bdd1b160e9c3058d94904b05cc9a34027804e00ec01c80371a3a4d3c6888a811a5a17449488d0d1a22347418084f7061e141469c82ad09222092540c59d0cc607dc40287671036412469083a70b8217c2486c3d51669209e413921d24650706325806d02f205d4189830903820354125482588d20a1c5ea477f8ece1dfa0e0c301062608b4325890d268a4d3c0e08d11104a07dc0f48d2d1a823452412c59f007619642ff802702e605d49178769104a1e0430b935910ba342411e8a8115fa067c134485d82f205d472241c189ee1424325803b07f60c04189822d121a4d1432c85ff269e05e40ba885d26a6167c0e08769104a1e043b7861726b24d6c7228d50a6b708f40718268a6a700ec6e283d516c9217601d935310ba37129a9c03b03ee07a45f883d51c6a35046f35345a69e142427b8d351bb200ec1fd8e3d07aa2d940fb81e926894d1e0be8a84a68b37fc74c8d418bae078a486c0390c9521761ea8bf08c970c04189822d1af2192c1808313045a05dc1848179268a4d3c9ad93530496091c0d9802506d64d949ac885d1a6a196448793471a5a19f46a0485d82e6220c0ba88a500fe0f5442e9363088606844865365a69e05cc441836b1a6238e403f83d110ba03e47375353a69e05dc0bc88f326a63a8c11c8dfb036600942c181e2a6a723cc0bc817501ba05dc0bc9361036600941b59352a6c70dac48786591c794d3e9b1934f1a614d163258301062608b42848177061213dc0bc83fb06d600940d9824726ba4d844799363268a34c29b1c219043a37529b0d361047a08dc6ff53618a1213fc27b85051a964d7e11c8d6aa6bb05e40ba80dca6a3379c11b8d50a68b34546848d11046e086c4794d7982ee05e49ae49159a2a07a40f88d1107fa34b2325d34506020c4c11689150a1205dc27b81791af2086c10e8d110362488c01283fb1a3a0db4690864b26b23494493c3a312ad192e10e817902ee086c688922309ee14241fd8d1506260c249a582451a12192c11b8615123d192e2c485831a2a0c4c180830909ee0914684864b046e19d48fa89269af34d141808313045a245428484f71af2) (ReplayFast.packedGroup 6 0x1014617417f820a03b407380571a110416013817f03a20412412c65d12c9191601985a30c8a1d8a3fbcd1d1a5a0e9c69047f3889e1dd63f98775074e0ecc72647f39c4e38d41d68e308eeb1fdc72841d18b5e00ec9a94105820a07440bf831306021dd40d881b3044e4d34466891d0fe608649a581b31a2a0c2498f8d09046e23423f9c5850362485c41288da8eeb05cc3ba8039006e1fcc42e8d111afe03b40be935a90bb1dd418083130072089c3f98867006e217410c8d0c90bb1fcc18083130eea00e4113810502e605d442e8d1d00da113c1d383b31a4234a4824921502c234249078d0e90cf05cc0ba8ae514da067c03689e490bb08649b947f38eea00e408281d115024d34908885c8eeb04140bc8177004a1dd42bd836d03a207c40fd92e102ea113c42e81cd10ce0e9c6f387f31c15219e6f587f31c1d21760fb8b35104b0e9c6e447f385d64b5a3bac57b06124dd41b6810506260c041139357123a23c41d388dc820b1dd45bc81048eeb07446968313060206c400981b3044e37449a6821926ad04160e88d2d02fe009c1898177060205cc0bc87750cde4d2c6b187f3104a21741138dd1020a08646ca8883006e009242ec31302ee05cc18481790b6200e40e692e1004a224412c888517ce0912082c0e3269a37442ee81f5020a38645cc8db2904b05dc0bc817d1b2a00dc012836d1ca238d40ba8167089e1fde1d28e868fe70744696817f2696358c0bb817902ea1fcc0be8d95006e009444f819102b236ca3f9c1d11a5a0c4c0bb830102e605e443f80250072089c6e8821914d91dd60e88d2d004e1dd43fb81d11d320c4c184824b1ac608f43f947f7a69605fa3f9c1d11d3234b40bf83130602217405f81e31ac6394497084050072089c6e8821917951dd674c8e35062605dc18484f70a0a05e46fb824704721dd49a681ef0b6200e40e68e19004a0d7c14d8e9d0922365423489248eeb05dc0b9817914de234c012803702fa36520e8c17f17aa009a0bfc0270eea07440bf8b311cd505fe0bf81b316f20744716817702f21fcc01c802506da39241d388dd03f6384c417835f24ba39fa3f9c1d102fe1dd40d98b791c5a009c300850909ee0fd418983010a0a089c491800903ee4d5c5b2803716c63a0c1ba863316d216b42484645a3d248ca0e8c17f03662de43f9864503a20a0e1d583b11c4d074632287f302fe1dd42ee81e304660a0c078863b03662de40e887f71c4e4dbc2e0804f00e2100497b47f782f205dc0bf81b30fee00943ba8849050603c428484f716f20fd41e880fd10cd1fde32287f30cce009c0bf81b316f21dd45988849050603c418983010072089c3fb83d105b21eb43d987e10e4a10dc4e28d4908023722322c7f3004e05fc0d98b790eea177459881e310920a0c1898177060205e41b68025007200dc11386450fee0b643d687b30e6a1c944e28d4912b635fa3fbc039123a2cd45b146458cce0ec4322891d166a2dba3f9c02702fe142427b81b316f20fd43ba8b3110920a0c1898177060205e471a83d10fe60db40128039006e089c6e88d95043220923f9cd6316f238d472883a30802325a141c775004e0a0c5988d2c850705fc3ba88491a1203ac0d9817702f20a0c01c802506da348420080fd10d50a0e0d98b791a3a0ec43338d0902ee05e468881f7050600941b68d2108022382141cd1103ee06cc5bc8d1d006e3434141882f1a7a16fc982846502d634a2141c0371a1a3444180830f1a320a941418b828eeb1dd428484f702fe06cc5bc83f5062605dc180817302f21fcc5948d251cea39ac32e8c9906da02fc01282330072089c00481f7138a29b45b2876900fe1fda64cc775165239ac0bf81b316f238b40ba93711c912ca60bf8027165216c401c81cd25c22f9e41d92d6965305fc3ba87f303662de41898301044e484428484f707ea2ca45f38b67166a0f4468881f71a592cd671a81f71b892ca664c8b2907a22f741d183b11ca12ca671383ff1c791fce1078b290fe6248a594c0391af11fce0d98b79123a1fcc1d88d2d043237423f9c1b30fe6484447847f396f224741c687f31a2234b464c81f7172d1fce078821907a237446ec87f326d9248e6928219001124764918d1c911b175c325400587a2001240bc6770be91dd60bf85d7166905fe0bf891f02fe361c1808313044e1dd440b934d111a3abc478c50909fe13dc2828d2104324c72446c17326ae00dc7578d8b26e6348240bcb2902ff1dd41898d87111a009c1848245123a05fc9b0881711e200ac10c8921138a1da43b58735243a34d416c93509a6b16bc01d8387079207046ab803b122924866b182371bed23c66e082371a91205e30092cc82ff24741848313048a1dd41808d87044e05fc2c288f10432485c6e4417f911a24741848313048a1dd41808d87044e14240bb84f702f22de41fa817f26aa009440b934d16c208646e283b11ba1205e28484ff09ee141440b876d12412de60bb817906d600ec012417f923a0c2418982450eea0c046c382270a1213dc1fa817f16ed24864908dea82ff4d3428484ff09ee14143b6817f124307a498e491d86120c4c12287751b0e22346908d151a1234440f48237102e24569709216902f142427b803b07ea2dec5bb840f16f11dd66c3888d06260c2440b82450eea34546848d1103d2100411b8b7a8eeb)) (q (ReplayFast.packedGroup 6 0x498c013817902e6029c30f820f11b60af4024805d00b6015c49880be8187030c02e8b291229030e3a5802702ea030c1348105208a113c141c2831c920e9c716426981862ca43a5822f004e0c4c184817500b6015c12287f71bd639246ab92fd046e199c0758773124a1e0414182690b5e411410781cb11e11fde3a580c300ae05d43fb8d5b0756113a3fbc22f0e96030c184805b0626015c1228059009205d44928365045e009c1d383ab1c5a37bc6d685af247641140d792fd090234943b8932b1b1d030e594874b018608bc01381d1057a26f4082895b00b2016c3fb8deb1a4236a42e1892292b7015c0ba895b089d1fde02c805b0b8205d422783a70fee379c4918da28e97030c11780271ca22ca43a582bd137a0414696805b00ae01646fb8d631b66173c491c0710322204a3a5c0c31ca208bc0138313061239ac4fd805b00ae1d2c4918245124210045bd49fb82ea04148228843089d1d2e02d80571bee1d2c6b149db82e605e411280a693ab389c7168de70e963542446c0331119192e0bf89e68187192c2fd40bf845e030c013817302f2029c11280be8187142427f84f70a0a37fc71e8e751cb2030c6b540bfa6c20c4c1848247017e27544ed891f0eca19342e48a6d01d6352a4edce2d01d635424eac00901d6352215ec0fb0579247e01985a3245d192e117802706260c24335864b0bae091c48f810500ae4d845c0491f8c96175c013866b045e247c006806b11b5247e48f83130612091c0829361006a05dc0bc88d111a60092325c64b004d236e0b98179014e18a405440bf82ea036450380bf11b6101472449bd81be0af40bf493186260c249154903803a45e2446d23323d248ba444c5992465205e6f782371ab508be1178026861f00fc18745a58b4a205a32dc65b194521762f7844e90872cd473547f382a205b2187c5b1044a072a117c309045e0c041aa422f89fe14140ba816b02be275411781b3105e2de4259888d240a1fca15ec3eb24c508be0af816b09fe141411782bd0b4a4da44fd42bd93aa08bc1b68889269908be4ea822f23c203d4082422f93aa08bc2d2815f09fe14140b584b106260c24187817502760b6c498806d25c24d1c421866b048a217415e8deb1be6240c6f3493195da01ba117c15f09fe14140b584b113aa05dc0bc81751706113c3ba81d12446002c11789bd075224c24eac15f02d605d402b805b00ba2dd422789db13aa36b46d883a91b5127560b5815f00ae016c02e8b7500d600340b284f70a0a276c3ba89d525560d7c2464b8382ea37dc6f58df3075a113a5bac4ff0a0a12c41898309061e05d42d28b310276093c16d885d057a381c6a58deb1bfe2cae2028b48857b2cac6ab8e5f1cb2393411f82bd09363052595c4ff0a1213dc282817516ea3adc6b582bd093a06445954b7582ea214c6af8d7509320af46464853847e10144298b0e90bb13fc1898309049e14142588db11a8a36746d48db91b7e125c11f885c96d311a46164b359d623942594c00d15db00d408249d595da05d44988b2913aa08bc6f54b299ac607b46a54aed89fe142427b850502ea002498e8d4913ab10040c880e913b126f674381ed1be524c66f781ed1cd5240e1d2844e845f39440f68dc8804f009c11780571acd08be0138b3501662bb46fd89311c72009c006822f1cde0c4c180830902ea2ca448180fb048a08b411b8f8503224d3c57e4903826a2bb46fd89311c7208bc737817306120c3c0ba89031a6206444de817d1b32059470e82d1056a2752594c9311c7208bc73780df120603846984ae783222b9a576c05b004d24c60ba844f004e0034189830100ae016c02e80591ace37ec72a8db70b9e0e9c1d28e951d1624c41fe822d045e39bc0ba80fb02d638740f7920e926336dc1178e6f1bf60c4c180817302f224c469880fb0452029a498cdd5032201c407081e91025240e01a83e924c50b9e189830102e605e405480ad007e08a2013c22f1cde009c143c0fb006a01ba117c175089e2bb46b3822f1caa100459489031baa0c04187817507560ea474a8e8b25320b9c75382ad1b320a1c58d893103222de459ac0591b6d08be594822f1a62010402e89149653240c20684f70a120fcc1178d3106260c040b98179006a08a40574aed920608bc698840d06260c0411480f50a1205cc27b8179015a029c02083f292072a04481822f1a6200fc180830f00ba39541d583a307523a5471c8e8b0b560b9c95681cd12db05ac1544903845e34c401f81b102ee05e4911802506da38e41d18e54845f08bc6b3807b15d922260bb81791cf508be117840308023a8c8258e54845f103428484f700f60fe4117805d1caa222471c805d1caa05d422781d507563a52444c3d10746325a117c40d0a1213dc03d83f902ee05cc0bc822f1c720f444b68b28845f01ec1898177060205cc0bc8b79244622244b6822f0106240a594c971156e009401b817d1b312bb602b802695cb003406e4a6d9cea17246f749e58a420c9c37f49db83a201740b5877492b7074402e8d51074e355a492cb9716ee02ec57649239ac60eac6ab40bf91b6100c2008e5880d301a405f491d905e12ca46dc50909fe13dc2828d5b1ad60ffc6ab477f938a1dfc134474584721d142e4483585a207bc15a8b74823320d408c486b843a198c13448678962064424c89da90bb) (ReplayFast.packedGroup 6 0x143c55c51d58e521baa353c4c5099633aa19ac3350d4e1c328bcc53107e5434629983f2a1270e1c00985908133026401242778b623c9a0d3c277034d41a67e39068a00f0a6c803506989160a8c24450498a2614542878ad0a07b16bc1c14b8d8b5e2e3263ac03718e940e60b2815f18a1406e02e8738853300e4804429385320a4a803cfc7053a119a801c23d046e424a7e6c5810aea1ac2325c09d0c950afe19f82be9f87144c288850f198d3e1627881108d1b0aa43468cad9af232b224fc539093d2ace30a832515653cce00c800d02653c7e2a0813903253ba62c6857b0d6d1e163c2828c9d173ba40be8f9e8d6b24c498786b507ed397e35a901b030933b62da86b298d7397c6768c6a9cbf1a8474540d39cbe034c2c84eb782be0662758c00f001a0352069c9030046034a34ac69504fd3a9e681826317853a8e681826118113a766048d0304be2f0a67dc31f19f539fe50c811b1cfe4c2a67dc51b19f529960b7817114c93a6629684889d0714cc0918e829d2b2efc0dd8c049d171a7c6304e8780f6477a741c0a3030d39fe98b8c989cf70f3c64d46cfa3be4c5c46d86cf26251a4e2ef86929ceb1f6c2504e398aea38e2680c3411921333e0ff831d0e41333628e8802980f475c8234beb97d6333c60386131a012fae666860f17d533366668c0487db0ce41f64e6f86720c62735c1610331399e2d8862e9cbf008400d80d28dd31b0426086e899db1a8c67646918d221aca72cc69708b609fa72ac3390c5a37644144e5184e60a2a13ec6f304fa0c62726c71524a1392626a848c9c7b47542704e398aee19423a8c1150ea138d601a80a89c6309e416a4e2d8692389e195835a93f70d944fd42f9a65a0be2594c36b06de37045944e1d822a1a8c14645d58baa16420dcc69b0371386617e82d49c270d2440849fb80aa4b3c4fd4d4582924baa1a6d30b029235141a64e0f844e382e2d88df69c0f08a46ffc03f1bf716ac0e64df7807207320dcc1b9051537ce08a93429bdf15d43594deb808e3f0a6f3c3b120d11d463a8828c9bb308b41148dd5807e08d26e8c4fb07e9373664886c119f137261a388108c0318049b140618496091c03092609b8b005c00680aa9b83008c00a80a68d5b0cd4356852d0e1935fe1998d7e9b6736cc01c82a49aff04946bf8aa88fa70f6c3e992de9b7f0ca492b4ccd8c2a33326dcc3eb0c6920fe2d686308f331e6441f4db7836a06cc1234db3854a35e40e54db1a4fa08826d6c05724c136a637a92c49b4715fc3184d9d9b3201941224d99849609146cac5dd25ad363e6488bc303a6311202fc00f00bd362e1a48d088d3b1a7438c4d878d1a17f435842bb85761ba26bfcd791b9a0a926bcc2a50b6a0aa26bac7cd0fca0f646b5c4e908d5359e15385b1185d358e29583f289471b0422884c10272128a6afc3490ea535166a282d49ab713bc2454d578a0613d424541dd80ae016c122414d829a07726a8c5830b12191a6a5c4fb012201e2097c331025e02840c24d49a4da06526a2c5e100c2078a69ec5d30d9134e631e8ce09a6b00d41134d3180b6314a696c24b048a1774695c05b25ad34a60f0900703be019425a4d25829605b2690c2eb0fe51c2e314822a8c4b1894385416382c6066268ec4f10a020fea1cdc14707353466182922c9a2b05049414d119f9a05b264cc0d119312de696f87d316f1343e0dc82a49a1b07149324d09a35201cc02f4cad8d620aa25bcc51d0c2a2de264cc0cf004931d608e8024985f0a9c154804303952fae3088bea957b14742908abc985b091c5f3824a81af468406b818a97cf018496b40d7807a02aa02fc1992352017c06b4b8d80820e2a5c1c05b03bd0a4e149831896f3020420a92d896eb14041f94b358c1e4c523aec3410eb92cc644692bc83af0eac0eb490d8a1e4bb2108c31d042117360f885cc810f17040434843876232b22b7c3b10add208e028882285070a0c42140e381c62432594c53124852bb60199002950300c481e4285809a0a12536c05d050d153e019854e93f7015478f42c380620b0a4f5c32525c9279e19b903893b707c497e49d586924a5a4dec4050cb2171c11e85ff0c85256e86886d10db21b5c867419b82ea066a14bc32d0311042614b8108857b16cc15e4931808e3e12492c32f18e9248e29a8b8c92430d2496949158a8e13642b248f19f8e411411348db83164c5c055488d81362aa240fcd2b1a52142a40bc3330311046603880290231204638791fc8fef151c3898566869b05241a682d08e9746a4227472b848e092c03991dc8c9714cc0c543ed8c5a1c2a1f2c3e507da142a243c53f08a21cac250410982122e7a15ec045090d09b62d692a084d3158438a422f850218e20ebc05504d905fe40f81d6818716641d98810817f02fc0618027150201ac594810525c20af4822921702fe393472483af1c4d05fe0bf8e31075238b20bfc3a50746399a05fc22f018602fc082817f0612016c1898057048a279c134805d004e24844f5877503a2205c1d583b51c9909a605f822f004e2cc408280570612016c189824526c2192a05fcb290186009c0b984ff0a0a05e415e80a713b64114107826925c2012402e805b00ae0164258800b0e961dd42e880be8e9705e40b980a7041e498c1e4822f0c3e2752134c02716524114134806e8c3f168c44642699652))) (q (q (ReplayFast.packedGroup 6 0x67402d88351c6e27ec6d3483586160c5412283a7074a35946fc8e89046e05ac41a4a6d82d60d52503c40101d6281a4fdc30b062a09146f48d55046e07c457342db833a0b740f982b505a227a457580b7171d0ae625c82ef06160c4416d84fd033a0ae46cf8dbb1b42351c11b840503de2dea15cc2b91a9a353c4fd8d76857329b46f28e091c02127415c823d182929b64298e211d7627ee0f7849d172120d66da8df906160c4441a8e1a805300e4014857b039a1d361858752805300e403783150a0e0c0c188802902321d349b393771bd51d3601c84b70a0e0c54037802902324dcc5364119850e03e403c4029807201bc25b86f5062a141c379830309fa0c2c27a83110a0606c401280ff0e9a4d9c14380f926ba0a0463a811102be050c6d98d791b3208b42c88b8303a24d5c0148e4f1d12207c7198d611c2e37d42e89003005a01c40f781af13f500a60148ded1a4635647158d8d035e01341b18465023100a61d28d1f1aaa37a46c48e0d005201c40d7823703de27ea9b3c03900de12dc18a8507060613d453689311f8e027c7e783f90bf618249b393791c960eb47365379876a0ea472953679c9e3a241d5934494db29b49b38e4f074639a29b3c3af074a392a536ce2b1c5e0ea471944b78072017480d836d062a141c0d884b714da03e403c802526ba069c072535d862a0c0c0e381cd0b6208b23a6c16102ce044225bc74d151612dc9b1816b0d764d7225bc74d1516406c2ea836d071a1bd418a8507062e0c0c27e830b09ea0c4428181b1126216dc6f5934b096e3f1c5c686930bb604b47e7881526ee12341af8f73076a199c9b38df503e208e45bf5377a5324dda545d01b0baa0c54181830b036238dc49885b71bd64d2c25b8fc7111a2e342ed812d013e3f3c6fc8e9b1b2e34bc123822d04720744736865f02fa2a2a9b8c6d90da238346768e409b5f3aec3688eb4808f011c498474d80ba4dc424983b3076206c437986f506da16442ed85bb171a0c5428383110a0600e480d81cb041e4de40b0816702d6044401292b300f203e40728df11b5e364470a849503e21d329bcc0df1cd23a3c07c8d611bea1d1632e81f1009a1d129bbc16712d9124e02e8492a6e301742499370a6eb08f45e753718baa017401c901b06da06c45c681cd1bf24dc473683af1d124dce0b59352a6e306bc1408363062a141c188850301f203ec6b28d2f00f201340128c7501fe04446cb811902c2119474445d5836216ac2ea536f856a2e525c6c6f50de60db45c644a78de6129a9b6c6d11c09129e2ef84a70d8d4da636e8e4e8f7739743688e62808f011c18a83030f7533b637986f1053a33b29acc5db1ca51eee3dd93590459175637a86f306da1752255c6e30d9612ac727523387aa48ca23fc47f0d614d9e7278e331d1e176c9a54d3d8de634f29b1d3631c660ec47345365896603929b1c3b3076a38ba9b0ce810db238529aece430db238329add35b07560ec4715535b9c960e9c71745e58bca385a9abd357074e0eb471953579c9e0ecc71553558dc6393a9a9c30306160d529a8c5df055d4d3e27e830b25c94d362ba86c6a6971bd437981b106d616dc2c85347846619429a1c5c10b8637b2712c6e30dae38922f2c6d91d25172637a86f306160c441b585910bca4d0c02a8a290b921ddc3de9255092a1b2c16893470dc605849a253479c3e074470a53459d1a074473453439bca381437192991be94cb66fa89db1ac1193e2cc85971c810a162e781e9050a193c48f4709865e1c22995c1f100aa05fa98cd319074e0eb477853199dda0ecc77c5315809a07c411b817ea61f086c76d52fd80b61ce2529d2fd14a6185451a52fd8c26184451b52f7865a061214ac2951e2d4bb61d183cf0b3a0e4c000923282ff170c0bf52e58332113a970c547259f0d240cc4dd5853a3752966c0df08911df614281c10e6a1dca133c055047217243be8266a593040408c52558b9e4952413c3d5005a209c3b74a4f9d4e293a74ac05b05a10fee29583fa98d33a546344cc58a0213cc2444bf997f2185466252c58a8a493a95ed2bd145a108c51a52bd885e10ac64d4f339e664cfa95ac42d0866288a956c05b03c54a863098b70a52f0cbc38347098e221c228d3c52309a6469a93ec5210aa647c481747b1a64e18bc37a87b0a4e30cbc388835aa4db17ac17186eca4c30bbc99851ff84ea0bac8ff42f189961a7c28e86ef08a214e497d880910161f948d2846b0dfa1be417883cd0ff9497619586048d5314544e64625865e1c3c312462b8c561aa4386524389c21a949384d4585da3512251c541094515be0f8856e9e3f0d0478f4d15823e345255ec51315792456291891486030c4c05f8609060208b26dbc52726311cae6db872a88f30cdc23c4c55874631525c8c135172148c60fb81e9211109f60bb827c9e7b0a9c3d182a49323400c79e82391edd258619286fc92bf130c4b084bd12bd130e26184c91321069e08e81a6a45b14f429c8b56971b178c2c843ef87de2e32303c2cf095d082e10586068157007c00880aaa42b06c490a4d0d866208a4686822ca45714d438652239f5e05f47815215836a08a2908c5b10c6d483e3df83f6a40b28e42118a30a3fb182405f41a788b6069a8f4c5110a1e28ca46dc53523be01cc46d4c2f985e160435851e18d823fda8eec5150a22) (ReplayFast.packedGroup 6 0xb45ea8e5304ee396c0148a27103647cc44483c901e219ec732427784ee083c1878d23005a2f5472980290cde03c41e488890f5a1cd40e0856d1ab1076e01484fd0616406c07c874a80a7000c72585d51cda014c0018e4b0baa39b41b686f50a0e0c5c27e84f5036216d43498ced26c103ae37a86f12421014e73e80058da21b7474084a71cd1000e00181db171e001473680531cfa07ec0f88e151be21e94923405383f60d7c70a400583b6000c25b85ab0c9e16ac0018053171e076c25b80290dea0c54379830b09ea140c0d88e71000a39e42e385ff01d616442e985d71d0237c415c8d271bfe091c11c81ef1c2a0e441af87611aba39f46c88491080a2da215cc1af0b3a0d943a387a90f6a1c6435f925481d700541fe800303b639c40028e790bfe171c029859d171e12dc1b28029062a0c0c27a86f10a0608b40758e150ec237546c884911cfa11a4161899f10ae1a72075c5ab002a073400e8315061607bc6f8839104963502002c00303b600143388e84800b1bd492d400380a62e3c0ed84b700521bd437981b1000a03ac2d585d10b2200541fe81cd086e191c00a8315060613d43298671045a15c41e78003057235f22b8c6711d6510de37a86f10cd618ba075c05301d60f3c1e884371d2e0c3c6974437800a014c07583cf07a210dc2b8830f0cda350a2b8c05301d60f3c5c781fb03e2387c6fe87a506be019c3688ea8886f076c25b80f11d2e18341c940eb83b612dc01480eb01e210dc74b8665193510de0ed84b701d603c4002831506060e4c306807b045a00e48eb81ca87271bd418a830b0c8e036c2ee824481d700140148653072603ac1878d2f0b96183468540eb8726194c0298b8f0052196c74b8d2f000600fc6b240038b3a013c20080eb086e31543ef87dd00061a248f987b50e764bb4060857104a2185a32dc0050726194c5c780290c1a172c06a81fb1a9e1e941af8d770da235ca306cb8f1092183401fc03f0c87015c3bc460d83e2345a2e5c40110561ee43f080e9086d0e4e03d830b00721d4c9ae40d59aca07c46a64005971e001406a83931d4a172c74d81fb03e23884700835f0f4a36ba2e5c6771d790e4e0ed8053096e00a41e78c9c872300e427a82b981ea46e493240d5800a076c02984b701e23a941e7866519a500160ed84b700a603541ff800500520e44078865b1d2d03c637a86f11ccd00160ed84b700a603541ff80290dea1bcc37881b10ca60ae42d88637000a257430c400580a60ffc18781db096e1bd437885b10c6e083c0028b8f01e20f440fd81f11a36345c1af85e11a761b4469f40f187fe076c25b8029192d001669780f100090ae60ed84b700a61a0406ac3ff0dea1bcc0d885ab01aa263c2c840d58b560ffc37a86f10bae03543178391062a0c2c12382b887230f3c32b8cc0857337f432f8239186503562eb8029062a0c2c64b83cf07a203546fe82470472307206ac30f0571014e0ed84b70dea1bc43d78e370b56014c71d862f0cee391a029c7af1c6e076c71786f500a6194c32b925b1c7d014e0ed8e2f0c1a38fc1ff860d1c7e171c0ed83910f5e38dc71784b70052325c2e583d3105a347c3de807320820e4c6f4804900a6175c5f38da701ea052406a460d872218243d78e370b561bd418a86f3060606c42e88591002a072c11687af1c6e16ac0d886f30dea17442c88015039a072c0ed84b7062a13d407a91b91a19172e3d78e370b56076c25b80290362325c2e585bb0ba2175c71f8de90bfe4b422e5c6f50de61bc42c889031316261c3068e470ce238fc2e38643046608e46a08de887231ebc71b81db1c5e00a46aa840107221e0c3dc4391809e1bcc1c983910b76172c24a86c71c851e0e37a8783137a38fc2e886470ce2391a3d7cb8f03f607c47068de900b620bc3d7482b809e100497f47afa6e2390a38dce970e36019a327c6f50de2193c3174747805a48ca327c6771d090ae633b8d4283b7076c25d874d03b612ec15c84f50a0612243278e371d3e1d1c3708e1a8e8f118c2d084bb071a00a427e86f10a0605946cb8a810f5e1d1c0af84b11b6a126496a86a119d1193e0ed80290b82193c4158e4118ea32846de815f10562b9c0ed4c7580521edc8f98a811b360594573c6e31c4520ae36e81dba6a630540ed42c78de6178416341db95ce0ae41c680290de613f427a85031d1238cc74985c119da12247488c7503b6364c02185750d8e49a436441db871a1bcc28184fd105637d402a82c308d21ea432687b52082495424a92a30d963a3c15881db0c7a33ca63ace891c6600a41af87a51d2237d463a81651b2531d6329846903e24c12573cc1526a60ae45738e888e9b16d43a64c1580522e4627e830b02c24b925c7c02917412e1e378871495cf0d7c573456d81f20a62021c0430ad909a6378826895cf1b44748469d8d3a1ea23a6c6f30de22e1c3a649fb994a18f465b42b997aa16ac1c686f5062a1bcc27e830b0a0600e47948dfb03b220d414c806f00b24bf412789030ba60ae241ac315060627ea3a6cd570d610b6e2b082da83b317440ec42db8de20b6a25bc50709ea0fd418783f285b719f438a4029896e00e4014874d1bf637ac41a8e5305b64d5a4fdc0fb04590b6e02d80591b5637b402b8d5909fa0c2c188806b02d60b6c70848358e9a37ac01c8dfb061600a402b84fd00b2)) (q (ReplayFast.packedGroup 6 0xb661ff898e858b0dbc1b885590abe142a161c5830af617ca15cc5212552279214ec69f24f9079e2ae8557237d06f60de89710852261a0dec411083a25da07fc46906fd03ae2ba857f0c65021e06f8039010e0eac87c80fb01f23bc47a780ff20f203ac85881bd038e072c2ba883b1a5503ae02d8f4f071a057c3d28fdb0ff6443c25a819101d506f616e832b207e18145c140ff807208dc4ed87730f0221ac8848ec52645021e01c81b1037a43e446e81e700ae03d4778844f031e03141cd8b97004a3f6c1ff80ff2216212483c882321620d7c0b2910d0d1e165c53980871552071a0f3c1bd21f21e6c7a741bd81f63bc407c8f4f0caa442c03885c101be3d3c227818f102641e42ee805b1a5605240f34087841e037c87c80870cce06f440e42998b3617c213bc4551ab6493a135c32d231d093e2a38564847f0c9430885130dfd076e1e8864483b317bc2f48af882ff03d40af805b02fd07062459293091905fe3fd844e81d7127457a40e381c603ac07883b51fca06447ae40f19fc606447ad40eb87520eac84f40e381c606447b38f65075a3d62071cfed1fc20eb47f540d5899e0f82034c5230ac5014e1ae8355065e1c52023c1f52189010e0218bbf0bd22e72021c5eb0bde32c2014c033256d000e29387088003305400180291cd200049a58deb008e385414e8e7d0dba1b4c02140478db61b8c021ce810ba639b201fc7270ac900a60238000800700046f58303062201a40019299090225b2001c03f00024d2c02980d50bc2010c06a80030d96000441d8dea800700049a580d50bc217642ef8053007e000c2db802909fa140c0d884b10d8a038c6f28e1114523882071c5e70dc61b7c25585c91d1d035601f80531c4a00fc2f2805380d200042db84f50a060d7c02940698f7e0002021c1f103f6379201fc03f000600049a58deb126200a418583111f8e1efc02180691cae394c70886290ba2174c2eb8e5b1cc60b4c6f6865f056e31e2034c12d060613f4188850305524a6403485d30bf612bc314871b1c3e1b6c74640699c363a240348df90bc21b6c750406983de09ac5148ea10bb23a6a021c0010f7e3f1c2db850306be010c0b5839e807f00041b98a8a8007038c00089310c120c54181822d269600a407880030bba00fc1c9865300d235647298ded0b2a4c52034c003000224c43048315060608b401f83930ca64d2c2ec85dd01c616ec0148069080235346bb8d6501aa01542ca85f1100e20646a3864d0f6a0584958932c80d300a46524003800224c43048315060608b4071840d00061a04075803f00d200a465140eb800224c43048315060608b407880eb1cb503c600089312036027c7e340eb8c1200044988315060608b400089311f8e027c80d823e81c700044988609062a0c0c116934b005217542e881d5013e0a6465282c300d310041ff8d6e80a7010c24640038cc2195c74d400180a6103425b800300520c5418181b1000216ac2ea8e2b00723ca46fd806901c6395c11683cf01d6396c64b839102fd03ae37a86f30ba216444bb86711cc9038e00185d500a6103425b80f10cee3992034c00300021754029840d096e194c33280f11cad00060008053000638ac72980eb1cae0f3c01c840d096e00a418184f5036201a469180e31bda07c42b788df1ab2015c127417f88063562071c0031ca60c0c185835500060ae2034c6610b32209c07180691cb621246ac40eb800638ac029840d096e00a418780f101d6348c329820f005a0f4416c87ad23e61cd440d81c11ab201a44248e5b144e07ec15c8e1080d337b49a181d8800300040bf806883b307c4421417f982a0db4029840d096e1bcc0d8874d02fe1b7436b8ea91d7e03c407585df0c3105fe1b686f50a0e0c5c27e84f503623a3474885b10da21a4c749406980020db4029840d096e00a437a83150de60c2c0d88e971c6e0c3c2d88d2f171a16441e88df90bb63a6c123823918350006014806900023a6c27e830b02fd000601484fd0616000471f817f9d5e1d2a000c30b06220004247817f0d7605840b582d482ff06c40008b8d0b6a014c1e7817f1d6a21240d88b8d0b6a35cc7488053081a12dc27e830b09ea158c8d48551174a2d040fd81911c460b146de417f836200045c685b50a0613d42448053079e103425b805d02fe11a42318d9302ca4d4a0bfc5e317460e840bf86dd03f6385a0bfc4fd0a060b1448e400180a60f3c330860906da103425b80290dea1bcc0d881d90bb616442da80011c0a05fc36e8df482ff381427a850302ce36142488740800307c42e185db0cc2165437a85f1103647cc4e48001268e05fa0ecce010d0207c45d3406980a6195c31d8609081a12dc01481b1007207643408e7b0b2a017432b863b06da0c54181830b09ea076c127824b1aaa01a498a8de8849f03d40399265004a046c8d041db8c120c54181822d1a3e0f4c10e8bec83b3014c32b86091c6e0f3c31d8053081a12dc01486811935014e001805304ee182412781d903b6394a0ecc5ab0baa3ca40ec8835058708fc72d424f80a6000c12781db1c2230549aa424f83b633b40018e5d182a4da211fc0390c7600a418a84fd06164bf4804806f1bda35641278059047e3074502819d016e2c2a13bc00303b638ac72b8bd51ca609dc0fd81f11c2237b415cc7a506be1eea13bc30f1a46) (q (ReplayFast.packedGroup 6 0x40422f9c57b0b1a1acc00a835d039a0bb42f989bb0d4225222f9c583003a4b5c1b6836b231644848a690a920ce0e9c0f688dc87f726ec4a484e113450fb62f983c91aa2194c1b6836f06d60fb435d853307f643441fa866d220a44bc8af87410b821d8c187800887f70fb46a885890b0619d4135865087db35441fd83610cea0fb21fdc54d1aa2226c0d283fb0d561104383886312421832355c5f311361dcc1fd801d002a0dac35583f70eca01ba3b9c3c91aa2194c2bd836d002a0dac314866d0cde19ac882912f22be1d042e08763039600223b1c599006607dc13743fb8be60f246a886530af60db400a836b08be0fec314866d0cde19ac882912f22be1d042cc85c106f247cc40d876325f10fee6a8836f06d6358c1fd84410cea1c1c7168dc08ec7072c0fb80088be735441b7836b081a0d842f983f31ac643441fb889b0ec61d9627781a100f616242c187650ca11da6066837e8ecb0d1c98d8765118e22f44568e3d19f51d9606691a88ec721e40d2889a8be71d8c20687650be6226a3b2c879083e263a3b1c1a510f2354433686d50b12160c32880cd069e06540af835c8dab068446545f386de0dac2f9456d8ada1d8c8c686d521b51d8e36886df21cd15b6872919f0db2462a21bc56d086d1c5e2c4857b0e2e18ca1fdc36f06d60fea3b0c16909211d3643f81a1113d1d1e4a986c113511d0e00082288e830db41b59105225e0e9c8af473580020c5418182288e4f21e40d188ca8e3716242bd836f06d637041fa83f70e2f14c431845f38a6617ca383c70710b2068c43d470783421c1a384c8c103422242383c1a510b51afe95e842925691aee1b7836b0ce619ac868469d8fa2203a330c7d70aa5183626d802a87db18341f68b2881ab198445888b5114a0354463404783ee011a349c55319ae202a344c5130a2225ea330c53b0a7a22e232dd06703d242a232bc36b06e214ac24846558a2a144444344838e1e248c2bd858d14320d74241804a8c9f104c1df903a8c9b00047c646458a36186635191bc8c2f0ce431387068c1b11041b0c53106c117ce04e83f48bcb104c96c45e38af6163435986b70bab14b42e8c70f0c4e4cea2e5c33b03190d5e17483568b2b0ca42ca45c98a6627da1edcb350c1e21343e883da8b6f0b8c0e990748b2f0dbc1b5862d013e479a2b6c69f0ad9165613a82e9055115fe13a82e90ae30d14168456f88220f822b6c6a1126d0a9e1568169054d0e46405855286c30dbc1b58a8e858b007400a926302090a6e4dd829b12ee1854487429b8c1e1844480428583ee07a484841178a8a12c2025c96b00570d8414285830af600ac1c88116805700ac02583a506d60eb414283611c6e0db43ba82c505350d8601584cf1361012e240804b06da0dac00a801d050a1dd4037836b06da43b471585830af6007400a80f901f63d2c7768361204607347c6907703e208dc98d88d286c30dac1b68583003a07dc4e282190eca233c326832b13b6181496b907680970db401583b31ca60dac3ba85830af6007400a804b217a0d840fa81ef20663e34841436186da00ac1d98e5306d61dd414285830af6007400a8361206612dc07c8f5d039a3e3498d9083046e234a234c34724890d861b6802b0766012c1b09083050a11a425bc0150957007403744698b060db400e80fb1df6078c10c903f119d012e01583b3050a007400a806f06da03e407d804a86c300ac1d9828506da007400a83610ed21e04037828701be03e477d8f5d04322f821b0c02b07660a141b6801d0ec60a1c77d428580560db42408285074a0ecc1d79124822f4a6c2f9404b9eba0db477d8071005a15ec1b0801502be05947f28fab022e012c080817d1b061d0c8198717039a2aa442a4391803a059400a815f00de00ac2c1857b06da0dac2fb92910276110c23384b507210a6e1b5829b074a0eb488c429b86da0dac87b83b322850a161b6836b050a43b41da90e8850b0eb41d490fa84cb086c48f40f1869e4b4a043c4ef234100ae2c1857b0bf200ac0008015003a01bc2c1857b06da0dac3ba8f8d01e20994883907903e2021a132c015003a01bc1b580f1095603e4143802b000215ec2c1836d0eea3e340e581cd111a0a0406f8361074e42447858f6d035e01542e7826503de432c0af835f05363fcc8b78fb108d24b22132cf6d00e221fc409817d213e05647d840f1802a00ac000801d0af6160c1b5836d0eea3e3403781cb039a223406f90eb226242041d881f10b86448c43f828701f23be47ad817d00e23ea4409815901e100ae2c1857b06da00ac13285f9226109961b6802b20620dac8758033002a007403780df0b060ec4891828701f23be47ad8219138a01c43b287690c9a1cd44ed8085210205f496b81e31f520ac41198159000e3f8a015c5830af617e400a801d00de037c2c1836d06d612ac14380f9096e09941d39319204e3d3c0158071043227143b287690c9a1cd44ed808520f21a3c96b81e302b20ac411980071fb509962c1801d06d6441c8268f0b1eda08643b182850ed242443c081e30466099225bc01d06d6160c25b904d03d207d484890cb05da4b5a261c2191e1912de1d381f7204d12ae25590f9074e453a255c3ab0746441a240c5830af617e221bc99f0d46250a1fec36b06e23a621c8c4c3134a12fc4ca437f869e46a218bc5250d55) (ReplayFast.packedGroup 6 0x3de22a84d30911034e0fb82190efd026600a808f0131011e00a8095251100ae066930a804f1f9c3e7401d8a921da200ac2e9004e26c435d802713620b0c00e80150e1224b412c874c802b24b4023832b096e181414d801d004e26c41418e2d1242034c18487470e2a165c0de82d91012154c25d895f00560ff4381801501ee27ec8b342d9896e007401389b1008e38b438a8597037a24b416c91fb136e25fc4c7863d24350b6601389b1125a0db40c781a105b20b0e25b801d008e16242bd82c286db02cc18488ca86d70c9c0c14309808e0b1619583490876057c1aa42c381364bbc926862f002b011c2bd80151f8208ac17781cc853712dc02380271362143428985150a22279c4438597112908ee1a2823a81a7160c2c689210d8d008e1a38814803b011c01389b10b0615ec00e80150b1a0b0c01182e906121b24906836b069224843a987470bc6073406984370536482c1b6825705890db643986a110c10dae01389b100461c9a184d25d008d0ba6023832b0506160c00e8347102a181496b4023808e0cac14185830c0a008c1a382011859008e2c1858d008e0cac30286c9058615ec00e801506d60dc49068023069224841aa87530e8e07342f18eb709de034c21b87610911034e0238653041e0a0c1b6914b2332429c83281e904cd008e0698047003a008c17480dd01364bdc07e867b02ca3f02174c89b004e1b544d842d990f602ec44540d38586009c4d880470656160c2bd801d002a38b406991972146463c1ad81e30bc60734183847905b20ba42c1801d03c60c242c1858d0d9242a485584370da61d1c26a9098861308dc49642e99e7e3ce40f4874c85b3011c195918f1c5a007401180dc81a7011c92880471c5a16242c1857b0b1a034c1618047065615ec00a802306ba0d6c17783070bc6073411482270c5202a414b843710f2039c7c142c5834a221211dc2e904750a6e46b86a111d503be07781cf83ea07dc0f4906e808f005402384aa81ab200c2629000808f0354023802b11fa237412f89648397400411f404781aa009c4d881cb25de011c384874d04be073c4414047808e03e40b0843a839703540238027088903562bd8047081a009c4d8858d08821aec24180d512420b1438787651016469414d802b09aa1ac40e5429b91fa255c96f8966839715ec00a81cb05360fea162c58306da1634851835d0d920a9e0b5815f0969035601389b1008e110435d840d01f20b0c4b582a700560a5c0b0843b01aa068444d42c3865e1c3c1ae8b9b02d600ac22742a79362136c4af802b11fa255c1f0896685370ca41f682a6839f0684452404792d600ac0e7829b008e1c6c0b38af0808f073c14d82d901ea4bbc01585830af600540e585f702c20b0c0b582c5008e002216cc36f06d60fd438b83f6858b009c4d8828306da10ec384874d0bda456489284051ecd011e02388e08587009c4d88417085a261a14dc28305361204340429b853625ac01580271362073c31282c5082e0b64161898a85b3009c4d8836f06d60fd4277888b034222e40b092ce85870a6c30480271362144c161884f0e5a25ac1628417017e073c184807b07e20b648df4317868a0b9e70c860485b3009c4d88513053625ac01581cf0c4a15ec2c6890511160c940c181a1022622e41a485490ea6194426d42c58c1202fc14d896b005612ec01389b1039e189418482c507e246fc29b89bb0a26400416142c5853625ac01584bb004e26c40e7862506de0dac1fa850d0d76154c40591a513760b0e37f89e5064a220a14dc1cf12d60cb429982c50055079e1968604839f009c4d887070b0615ec2fc85890af6073c0f38632839f073c141836d06d6449c8b090fd22ae0e9c0f38824839f0b0c141860905360b9c0e7857b002a072c16c800885cf1c3c33f429b8586079c14d42c3923625fc161860905061a0c30a870f1375073e0f3828322b20dac87d829b0c1215ec00a865912ee259448783750436266400486ad039d0b6610d8663121d079e14185890af61a14340870f0c6d058e22784fd0616058a025c00104360022013c2830b1215ec1b6804b0d121c4c388855d0aae15840f38631062e0a6c01391bf1cae3a9416c8e7083cf079c195804b0d1215842ab855d05ce182405f91bf06131dcc9a942e78caa0c5c1738743237d079e195804b0d12155c2ae87110e2616242bd8655013e18bc3a181e706121dcc1aa4743862a1d0a3b9c16b00951a26025866b82d60d7232bc2ed253515b604f83f486c305a41ae42c582ce4682141c2831362012c6a885830af61634162843d062e0d84336866b09ae136435886c702d615b2328c6b30cad0b163288d51050626c4389804b0886156c2aa82c5237e19be185830306b519463378d51050626c438985890b0615ec32892510c6e17e4343466f9aa20a0c4d887130b12160c197866e8cab007408291bf06060c54000822689071a2424186548ecb154c22784bb005517ce176903e87db0c143a9428392d635441f6897f084600ac2f9816b06ba19c41b5836d0506160c2bd801d002a23bc02385ef001239b48628f8d03de42223a0d0c5215e0e9c85c470792fe10444c746bb8a76263a355c4ef097117ce2f983290d550d5e19483568d57354433a85890b0619be8c786508be7354433786730cea17cc94b933b0a5a3ba2306d05d03e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a02002c055005238dc7368005075e05ac744400580aa00a4002866f01a605ac0008dd303d237e40b28d9700b606cc71b8315061613d42818e89091611945ef825f043209440338d2f183e19b40de824a81a701540148e370002374c2d18033000a1bd437984f50de2140c0b18e8901a618dc1e4854f0f661c940e182810d663a7c244846305021bcc37886b919521a8474f40d380aa3a240008dd30b4600cc27a86f10a0616b49938e9f24721ecc39293110385019e74486f509ea1bc42818631107e4c9c74f8463194d00a6002866f00021bd43788067001238bc01985a303ee034c73c85bd0cba05fc0d68a270ec6206c1e491f30ece18dc01481c30b5a117c9888e7c82ff000400481f71c5e00cc10788050ece206c0d68a2681a738bc00080090cda034c37a830b0de2036c0bf857d263e46b43178eaf041e0f249ad861e81a7000418a8507060613d437881be80cf00143378001062a141c18184f50de2199c03383b101a619b44b1817f037f0fd49b5417f82fe0e4c0dec015006a0c442818073207105fe02b839281a70ec4000817f1bb607dc0698b911d1e13f418584f50ac603cc3a5855101ea28aa0bfc3b1000205fc0de81f11b861e946f186d71722373a0dec5bd0762199c00081bd1bbe2e4436e8dce837b000437986f10b5a1ac4359845f053e4c146c0417f8b7a0ec433386f509fa0c2c37881f703b61d8c14c83c910361d9c48f820f0c6e16b40de859900661d9c0e191f300521a8c69d40d38002376c0ed8d3680cf199c0008dc700ce083c10c8d1f01a637a40008dc70b360c0c27a803502fe4c546aa80f5251e49e20bfc0351bd24d6c02e806f01be03d42e68d5481a700046e380670432347c01a883302d64d8c0bf4067862a0c0c0008067044e371c2cd81f70cce00d40698e3f031a37a40eb8e2b00ba01bc06f80f50e8a35520c6c015006a0c4428181b302ca016c419815f02224aca069c015062a0c0c0008227006a140c33680db01a617745cc816500b620cc046823083033adc91b40d39bd200046e3859b062a0c2c11982451d5e38ac9ad932a80cf00046e381f70cce2d8c9ad80f300ce19b45b74067a53e38fc0008dc7062a0c2c6f4824704721d144fa80d31aaa03d468f400580aa000418a8303045200146e38e3b04362f9403385751c6e09049ad40679c6e00046e381f71c76086c2cf8e2f0cce1bcc378818100ce390435980f3050210e40df4181802a38dc0008dc71c76086c2cf8e2f0cce13d428383f3062a0c0c11486f50de62f745f183d30d02347c22e92951bd24c546aa4067a6b64d8c25386d11c85001627a850707e601540008067031a16e4117826504de002473e8181000a4d6a137c01504ca198c00086f50de60f3c1d88c9b030225543408ddf0b2217643688de284cb00540008315060608a437a86f31ba639b410d83cf0cca2f745f688ff07461a049ac8590845f005427a850707e6000418a830304521bd437985bb0b2208bc6e98e6d04360f3c47f422f836616fc2e182651be20f3c4aa418d80aa019c27a850707e6000418a8303045208bc0c685bf0b86099413783cf17ba086c6f182c71b8509be74082c71be109961d8935b26c6129c740422f80020c54181822900aa374c1328e6c831b13d428383f300020c541818229031a06b60b59362831b198c2ce8001030200241e78bdd043a344c0c6825d03e2288c0bf8dc2831b000437885f104de206c01891f31b020de414f845f0c710606331859d0066086c0c0406780021bc47388dd71d2e199c01985a303ee0ec40c6806725f2206c8f987670052070c22f822e80cf16fc2e18067058e37f20c6c0151d2e000437a86f30b723aa40c685bb0b8616440d98dfc831b00046eb85a300664be440d91f30ece00a435181c280ab005433780010dea0c54379830309fa0c2c02a81b30bae405c2c885fb0b4a4a442d486710cfa08a416d92e509ea141c1f981ad1c5e38ec94a818d07a6347a0d6c01509ea141c1f986f30dea06cc2c88593058e0ab47388e7d1d021a2c73c8001001206b41b185ff0b8a1c64410876f252a349a156c3a3055a0abc72b42ad879e0636000830309ea140c0b2929509220634156821b05d3087468942ad80020c4418182ad0de22a145f48bef24822f4a16dc0550cde17ec18a86710616092c02d8d4080ab0e7402a429b8cfa17ea132c21b079e2fc202ac16b0cde015414d826485b3337c61f863d19f90b0e4fd8c268537140c27e84af00020c54181830b0bf619c433b867d048e08a414d8df11bea382470083a907fe125c64f429b85360b0c164823916ee2dec1c78b7c859300046ed821b1d490b0e00081e904a2373c0048de3092e0ea4610429b80020a6c0f48dcf1bb6378c24b823917990a6e5b38b63071e2daa141c1e916c109966f680011b960c54181830b0bf619c433b81e9048e396c1148e570472086c5b0405580020c54283830309fa13d428185d31a7a0a0c16484b105b601546e58ded1c96169492c83f30452395c71583cf043607a45b2405585b60a0c24a8d3d05920ac42e9934f05860b642e7805521c61dc43bb87670f7a0e5c16d85a50bf64964338829b05d20e8c1328e7085d338bc1ff8e3e85b337c41d188b71bd10b0e16d9259053607a46f883a31bd10a6e00080090746371a141c6f30ba61b1a0dececf0e95) (ReplayFast.packedGroup 6 0x4c343856907e614ac1c443f38afa163c359816b02ca18240d883f307260fe422e843909f60ff430881a11d6e230a1f9c57d002606c401080a701ea0e2424684550436002a1f7c483005218242be8013036a006c2c781b700420c6428284f702e61424082847f015e03ec1f982ef02ca1acc0b5839f0711091624182ef090615f40d98013036a006c2c781b7094e0c64082847f0d6603d412288f307de380c11b8d70894f15f42c783530d660fbc46681b30362196a241c8ed036206cc240c48101dd0e4e10e821b1dbd0df61c986a106f900a62c2857d0bf202fc8e58329065a0c6c01483530906129c488857d0b1e1acc35088cd11f617bc8c544a785ba162c2c2857d0b1e1acc0b2815f02d6428c253887d11d2236429082730d421c04422884b0f221e246f988e308ce09bc1cf84f908aa0664472830b113912ae0d981b107f5129e0dd8491836606c43064483865225121fdd05903e2403a123d01d04323baa014c3fb06ba091c2c5857d036606c40778029203a07a4838424786ba162c2be81b3036a163c46a88e90d661a8483990dd0c6219b412390e1047223421fdc5850366163c0db81b1090203bc46a82e111b20fec97982d2890316142be85f888ff004c00d802102e6029c082445f836a06dc195921523fa0c6222ec93d0d4226ca21cc9390d4226aa21bc1bb20c5100e292920287fb224c308888087f706cc0db857087eb275c59b903087e305cc378833b23950fbe47a86a112210e6e29e854319c10e4e49f86a313350df634f893486f3104c90d437186de2894516436f885e10b420b8a3c80ff020403f8a8886db294c4fc89ff0c1e280214ec4cb05390cd633682308153005c00680a886230d24938430b82720b84360834123690c261c7918086070f64274846c85d30d3c066819485b7145c1ba83de859313848f892fa858f169c8fb4015865a14a479880152341066e351846e802b4b8400a89d4807b151c0cd401580e600f400a42ada3520a7e17d818a8533018c90c410788a214e4250404180820fbc1c585b30e19005600a810684df00548494269802a0cd2133c0150735099600a8e7e8497005464c4231802a1caa117c0152411076e00a92b283af005459841c3802a497a0dfc01508b906f600a8590804b005401241ad8756492c415419d81f240220c6c01502c200ec628418188a205fe28c924282c700ec1c240d398a60b540ef4067a23a12c202ac63924ea122a017c5d71a5500a633b8630800b4d4c02a8005005200bc72984fd0616019c02b80f902d63adc744844f074a3c9471b40679aca019c07d8d2f0002374c0af81651b6a360c6cb406780ce359472984fd0616140c0af816b1d6e36d44338e8880cf039c6b2403382be05ac2594029805200be27e8503223a057c0b59364805319bc00280670052034c08c802f00660eb40b1816b1d25058e0bf86cb02be13f4281816282ff0c0c30240338de613f42818e63006619d48e98ed904d249a2019c0331bda0c5418582471cb608e45b0416382d612c2017c66f000a019c01480d3062a0c2c0bf802f0066058c33a82471cb608e45e8416384d21b5c72740338002372c378821b0432395c691867b1b7100be002840d075a00bc0b580011b9e086c0b1402f875a19bc00280d302fe00a49a18119000200cc6e786d1005d00ce337800501a605fc0148119000209a432986750066099c6ed402986061d0c014867b04d24d5a0b1d34526ad00ce1d383ad0cde0014069817f268604642f486d1005e09a433a82671d6a00cc71f402f8a0e0c0c27e84f50a064d5c748803b0b661e8c0b1837d2342364c1e4881f005e1df4076817d1ac203e44e0417f9bda0eb41d38df51bd200cc9b64119800207dc0f88dc281a700140af811902d6034c0334119802a059402d81b3062a141c188850300763c940af811918a1034e0c0935680671bcc37885b308fd0016379830b09ea1bc42818005007600cc2d792ab02ca05ac24687530d6500ce01984fd06163ada019c033089d012e0fb81e91bf100ce02a800501a600a418a84fd061600cc02d805d00b2015c0bf819d048a01ac0c68237035a012c10d8a071cad06b65e589f5016e2bf20c6c18d1ac900ce02a8033000906366ae83ab1ab105fe6fc8ded075637c2019c033007600a428384fd061613d4188850302be0594037811102d63adc0b183f9013203d498f80e3113a229c12888a082c713d428193248067034c01483150de60c0c27e830b0a06057c0b5817f03020634019824502c64ba4259860523a506366f883b51be9060627e85030f4a12cc324417f89ea13f42b183031cda3a5c744821b0aa22db430281e9091e37e20b1c68102fe058c0c08bcf18660b2410d84031ad1060628384fd09ea140c11b935e82c7012c73c93751ab900ce18a830b1d5e1a041238163006605fe33386631ce1058e27e830b01ea0602019c50709ea0fe40198bed179e08e47528e7907a634da069c0010a0e13f427a85030012374c069931d00ce0ed46e784a72532378c3688dde80cf13f4185806681a7000400484fd06160eac033c15f25c9012e0258e708067000401982e91bad00ce10d82191a6500a600083150606089c8228742800b01540148e6d1c6e001418a83030002089c1078dd30b4600cc0c68df903d248bc3b5921d02d605947448d97075e)) (q (ReplayFast.packedGroup 6 0x2684287846d0fca202c97d82bd10ed05560648154897711c445d438b8716154a239c34909e90e2e34e83d8857b10cc20f8984808313ec2404029867614d40208029008a0af41c585af087111c61a484f50d990ede95f8552849f26bc01fc03f134e11cc23883b70976093c1b38969113215ec2948f7d0d9a0cb403d8113097e25f4325898d10ee02dc3ae8f2f12a112fe1b1836906ce15c2239c58f049d11c62c48473097e1504238813912a20d1409a824f0a3605bc1db82ed1e5e4cf417e89b90b3a0b52238c24f0a3605bc1b1836906ca12842c287f10dde1f944dc847108d512fe260824e88e7093c25f88af098211ca25fc24f097e2324239c4bb049e0d941b389d525c202cc09a848713190ede25d84730e22093c01f89a712d226e444c8543097e46ec1db84ec88e7093c0bd85290d9a044c29b85890af605c42a084728a6f1c444dc44bb849e00fc25d8711134e25a42a189b9097e10c4212845f0d3e21dc4be87e725de212c8178898897725a420685690976093c2cf85670a6e151c4c688c90832103c0b889b512fa189428389b88b3f14944c6840f12f9167637786bd09fd0ede8d287c2849f162c4d08899049e13640b78969007e269c2b487110a8626344dc84c70dde14842cf424f92d200fc4d3852309b2131c1db89b90e224cf412786cb12a223244c686c102720c249848ff6876f00fc4d38969098e1364206816f0dde14841db88c9122a150c2cf898c876f00fc4d38969098e0d8c1b4836506ce15042c284ff0ffa04e43e0895109da0edc17685430db2434a27fc36906ca13fa2c5c2971341162601f89a68ae3145c013c3d9004e11b2276c36306ca162a22fc36306d213b201fc4d7007d0f6e292843d0ac50ee635e849085730a5c4b9403f8a8a00fc15c85290aca158c1f583b912f90ef63e4883c87733df403d8013081a26e42a1836706c614741ec87d1109a117c227860f07b61be419083b90d3e16741de8876877317a4213836306ca0d9c1eb87cf0f8a0ee215cc2b91132067c1f142b98a8a00fc2b8897d11320ae41f589b885730ae44b445718a8648a443b45438e2626d21f5c5270e22159201fc5450a4a158c21f803f07c621dc0cf889887c72484464403f8a8a14942b185a307c614942b18565002600fc052836311461c447be832d118a0fa41f585890c2244221f1c5450a4a15942b1854302e205cc00285250a8a1c447be86cd07c6044c28584550ae226e22d1c43d136916161b483650b09167e1b483670b3614fc3fe87c08b3b23dc40b8906807f149401f85628b370d8c1b285e908320eda248c54509211666002850a8b2f4d44258459386c60da427085918d4a48fa2c7c4cd12d113fe27f8aaa8b1b1cdc236458b8bd20eda2c4c4cd031222ea15cc60f06c60d9c21282b88b0b13fc3f884a08b074b7c30a884d0fa20f7a2bdc57b119115f63898e2689bf146426084de8af7004c44c4571934211ce377836306d20d9c28c869f08e515464cb8127111d153e15a90808a87150c4c6452b8c1e2792284c60f0571141e28c84de89db1a7c28c846a89bf0d8c1b483670dde1a7c23ad19309d911c634d8002850b11c426f847483530a140d444ff86ce0da43cf44fd867614d43674481808e210403c43e78236011a134c3e72079099e29e8b5084cb0cec46d424b85d20b0a122c3370315005616f875a8027004c00a418d80260632023c013008d02660098098845f004c13441db8026099a0dec01304c906de009824a8367004c11741b18026076a012c0130379006e0128013836623b40d88481048a23b42c280130656006c1228351036d13de0c2818705f613d6277819889b7144c267853b082e1a4a25bc5290f2d12ce0e990a48957144c80084e0894f0b94810449188aa134c2594483891e181a043c087033109b6381826c88ff09e49a044798b0e18ca22fc6150fa5117628986a11072200a21cc33b2455100e17686ca853f065c0ca84ef053d10066f583f687fb223423c4107897a041a1fcc1150c8903fe01880fe81ef148c07b43f38a6218aa1f8c5ab1bed0a4e1978db680030004149427b84f61a621f7c45709150e4e19c862d1e690df604f870a848b23b42c2857d0bf209121a9d16302ca4a6a137c6f11cdd09160d9849103d207dc85041b788be004a0dac42925f506b626b8d24803748542d2801a823310040d640af887e100a053c1e903ee4272025c545096500a629a85ca8027004c1a3891712520944476402183fe481a009c0050025006e0d981b10232012c6e9401380520cbc00982ef06a9004e01483f10026008400d81b5036e0cbc18c8105015e189427b80bf0c121c342c291af00520fc40098021003606d40db832f0632041405780bf0c12249423f8175014e220448488a0814f06c405f832f06aa13dc304870d0afa163c35b801b020a142427f81750b0a03d407d917925321d2c90b815f249e038c00588a903762272014c48307de0cb4194816506a60914014858b0b0a15f42c7816b0d66029c1be846707e609ba053c57d0b1e1acc3048585002606c40108393014e03ec2fc868707fa184447383f912790ff649f88e907f306ec25543f387de0ca42be858f09060d4c359815f065a0914014801b03620fcc79280fb01f2110421f83930876117421c83fd0c22068446143f38b0a49642be816b0c12) (ReplayFast.packedGroup 6 0x2b6a17bc41f085632f215cc41f05710bce12b8bbc857b14ec66f42b98866337214fc29f179a09745be429f84a6095c5b5424f85fa0d32032d33703be019421d424b8bd64ca4172932e843f14d42e8418b8a4a10f43fb41079432046c8ef93170a32024c0ed409d8e2609aa01fc32f0c0900a60c58029049e069428a816f06d20d941a4821f10ee4b4c4d3809d131a131408386cb12a21b0427f849f1d8200fc73087f50e1e3ae43e389b52612166c1254107849e062c1a4802925a6269c26281a510ee263404e821f065e1454985802b1e5e02cc495870f136a18f4083421f83160d2410f8329031600a4127851502de0da41b389b9128e1bbc96991c3013a2aba10fc18b069200a4127851502de0da41b389b90dde4b4c4d3809d098a137c3d084ff1342213c36091c3205e25444a3869b23fd062e014824f0342232204ec09d049d00fe1b291c71cc100a601f89af00522262051c0930146006a014c029052e132c4d0409d8a72062a04ac1890a5e0bf417d80950116087a020c5c9013a14cc741811b0081026e0d38aa900d6011a031c06325c6048c08d853680c7052c96992e309ee0c1417d80c923423e140234029807e26bc04d8899053e26e415c88991432044c8ef836312420a5c46489a102e214f40d184ed10ee4bbc1f38029029e018c6d242b98136269a14fc29f134d0ab629d856e853f093c1f181710a7a141c2c5418b8a762602093c41d0aa5041e1b2836708161074330409b9132093c156809b03160ae450c829f0a720d8c1b48113024e041c4b9846d0fca202c22f855285730ab404d829f0a72062c1b18367085614448ef807b07150a7e0c58865082a2864089812710da3a1c25f418b853e062c15e803f06c60d9c97b807b05e621bc4ba82b905ee0f6215cc03f052e0ae44c942f3853e4bdc14b818b057a1bbc17983d710ca0bc420ac41110d10f5e15e83d7082a117e20f896e882b10540d188b2882b1b34277836506ce11c41a491a9026a02cc243896e87af14e497b807b06c60d9c22f42f38a7201ec1b1836906ca0d9c436897308560f643e587db0ffa12840b8813509750a7e0c582bd06c60d9c0898127024a0bcc14f807b07ae14e420a897308bf10ac1c5441587ae14e415e836306d211b43f2880b0b26154c215892e87af00fc4c98975097e0bde20a8982853f0494093818b05e60a7c4b984f5125d0bce09281270ace21b214fc125024e00fc179829f13250bce8f584ef024e10ac17981a305e222ea179c3490332056c755418b807e0d8c1b4836510e225e44d6842b0a7214441798113024e267423684bf0fc601ec04087db1226128419b81350346062c23988c485e74bdc01f89ad0a2214e4215836306d20d941b3807b07b21f2c3ed84a1026a068c23888c481370a5c04d42bd807e144c28e8974843f345429b81db0329026e156821f0136041c12789a11432044c1b1836908da1fa43e891df00f60d8c4c680b112f9041e01f857b1326145c4ba409b807e026c28684dd09c63f0c8dc82bd1359026e4dc82f302260d8c1b489a108da1f8c3ed809b024a00fc083829f89ea24ea083c1250236048c0898365020e04d428d8537053d0bce01f836906ca0bcc4c9899d117625cc29c809b030a13dc19b8135120e12848f792de85e700fc17989ad12ea22fc17b809501160a3a17bc03f06c60da4554818512760cdc352890b08d648f44f542f3937214e41b4836501362aa40c2833705e61fc4250813509ee13d445542f386c60da43f291a508d61a9449792df11ed026e03d809b12fa24641b183670b050ae63e787e708bd0a3e0ed8470843f0ab41b1836906ca05c42a084750a8615ec2c282b90aa225e410f92f700f60a3c25087f10f9a02c44c4428f8272079c4a7421f86c60da41b38113024a11b427689410fd21fb417982f70fa21cbc2b886a3097e0f5c10f828e8aa3150c2bd836306d2477c50c802902260f9c23685890fc50ae615685430af611d41b18367133a0ae48ef8a19005201ec1f385890f960f641ef84290c1215443878a2e8b1315040b8836906ca0d9c3ed87fd00c612822c2c4750b0a267492689068b0b150c2bd84750a8205c41b1836906ca16148ef8a190052044c1f3846d09da018c73a87e28b0b075c489457b8a1e14444b9457188222622031c36306ca018a2a1c4750a8205c401f836306d20d941b389ad132625d48ef8a190052145c1f3811308da1f8c3ed87fd0942018e714819100c6354a23ac54102e20da41b386ef08ea46e4446850d0ffa13fc2c288450d7a04d409c823b12964b7c47c44758dee1bbc2a0817106d20d9c15e8fc30ffa16143f1813908be079c4a642bd807e264c23a893a855b4bbc15e404183160bec29b8195055a051c02081da8a6f0324062801a8a370da445d817f11550af615e8297049e14e428d85430a6e21b478e856789ea217a29bc9a1049e14e428d85430a2614e4299836306d20d941b38f1d1d0613d445586cd23d6044c04985371265150e462899d10e23a0c287853306c60da41b283670d9a47ac0898093131214de23681db083e1f8c21d91fb0166101a28dc24f0a36068c438451b82e214e478e81a310da11d442f4519869e06dc0ca44f58a32164a23ac6ef06c60da41b385190d4a11d2276c36306d20d9c287858c857b189414b8a190226093c29c836306d2))) (q (q (ReplayFast.packedGroup 6 0x1ab46ec42998532176a31bd107222e126c7ee45db8bb64a7c12446318d8211720e5c41d039518be20f8cba8c57081c00d41b9845206e438643cb87961e82313c41105e117de10385f68c3f30641bc8c868c3b1b045ca461786920804306c0cd1b3a0ba2303c6c1165d0af629c82bc8bff107455b45fd8a9a39322fccb050c2a2d6a2fbc34b24a517c606380cb0035178e21483e0825f04bc4fe45d981060efc20886a11565175e387832f0c2e189c1168dd5045117461568b4a8b9b133c2a945cb8c262b7a2e2c6151a0d170e0d189cc8b7f10442148ac889eb10ac27a45bd860e20422ddc6af08cd169e52b92df140513ae275823d04723cea2d0d08903de43122c5c60f0c262c1a03fc07f139a020c50144eba11608dc7b440b7816e169a022c0450b15137600684ea806300c439f43718cca13721b7c36f06e10f5e17783d68593037c16440ff8b4203fa000d03f04020d1c180832b000116e602489f888db11b490245af8a762d2a2d6c53b161d08161018205078d16ae605860f1819082e1e2820a8b3708042cd8c2c8b4f282c4f180bb148116964ad916e8b4748c4004459f9416096452a459d9f8e23c4114445988b212d22cdc1cd0cda08a2275c01109d5165e382861d20c1164e3518b4e80030004113458f9c7207322c6c30d0222070a061c5790bf9014602880c288b31164364458ba0a21e8c3864589807600dc245458580b20174927427b88b209ea2a1c22d0a8618ba2c1d29f223a0b5a23fc0670279054e0a9847e84f71b0c13d457b80aa12322b9c5150a1e2b4a05cc4b508b2474a05bc0b9016a02da05ccb4b01722c5a2b8ce07045915be100832b251a4792282c5751895140e28285028acf08040ee806f007234d22a8c4dd22ae19748b044dd8cb2198c8ac41bf868e0cac2b5846909ba47648eb8da9037d13761a382011b3215ac00c84dc8a8708b42d882268a37001418c45038a06396418c40b7816e30d2122c2030489141e2788b7489ff111c34244078a760efc208840689fb290420b8a3089ef1a84631414b829615242cb927e86df107c1b78433194513d651f8411146d13b619b91a089d709fc2c092d6897328cc2088a3a827b13c409e44a1838601e223ccdeb046a1222236c42f083e10ac64b4421812206d60a781b486ef143c1bb43958a26144466a43778a223322024c37703420b2402489cc857f0b8c15f43779242278c164c1a5009224840c4c1a314d50126024854d031249441648714825f132c09742c98be64c6c1a380a1040205cc50c91df04de057608d815c83130b2410f8a5700924c6c19b82c9031229240528a39142e132c22f8a408593248402481a32636087c5af81a3014a0ddc5a341b5828a006a097c4290a221a7c30792351096213442787e70fa220042a984e709ca0f74983890c80930cdc14b80a1084204bc5058297025e292405082c91432046c8ef80910036012403d8113043e248409789e30a7a029414b91e9092a21d451c8a17036a1a8c40587e5121a13ac0588a40836b28e40da8a5485930a5c0978a49124204bc4f1853d014a481452b82c9142d04be1ca812f102e0cdc210d1b9049a049417781a7155213c427780910036053c02e84b907db0fb43464395834602944908395043e2d1c14b81a316a2068c5ae81a3162e068c2108b4a88a70b942f590de872b068c4908b5f034602944908b4712420dde14b81a3164e2d44265845f16950da629d841125f502c629e8171017610441df92fb1012202c8fd87fd0f9a102420384530162190431f837706ea0da43db839488bf14ec20884aa884310ac29d83790fae4bea1acc4e502fd0916048807909e6091215cd11d2539041e179871119f21284043c2f3149614d40438dc90ba20a7a043c2f3020e248c29a933b052e46e450c808714960ae41ac8ead06c30d8427143599496041c928846c8573117c753407581ae01d418c810982123c5c21c857908f1041e1798711010e041c525415d8462056e8ec8f16820f117c67c408785e614d41978a4b00260d24366931706b20ae40438421020e06f428c844b0d9605740ad85fb1ee51086179853506921b348f58421002e05646a4442185e64c5c1a4832f010e076c00d805708750d6617985350d9a0d2419786250e1e1744132835902b610ea15cc2b9084233da271ca0d0ad1137e26686a30dd90d9e1b38776897f248c21c866d09f910862108cda86f314ec05c82f78c7a0de2179ccff149612fc17b8a4b05e60d1c2be8cfd04c62ef226ed1d904fd0bce1798a4a85ef292c17b84bf980609745de44bb89762dac1308bba8977098c12e8c0085ef33e417b84a1869a292a179c2f3187d11b62368b7d04c630f2236c25b04ae2eea17bccf914960bdc22fc1a316ad0bde52580a505ee0a5c22f846d19bd127e0799168836f0d3c10083370142021c28c81b703b6352c8d440878282046c04344878af2487a02fc54713aa0d2402f900880d3136403443d986ea0f6223ac12b02d911ce63386a519d511b629d8c670d4e12ac675445f81422aa4092828f81220a3a20ac2010cea19ec61682290aea0732049c53323da3a0c36680930236076c28c440b86923aaa1f1c5eb05ca1bb21ebc12502d9028609180a125ed0e2e088801a805300a438f4369805215ca1b3c0290e450d962f486ea86c70dcc1ec434d834a) (ReplayFast.packedGroup 6 0x1624037427588ee0f920bcc48f0b724b5a0a6c275029a05e408e42d18a7a16ba0bcc1790bed00ae1748147028200ac066834f00da0b4207fc5ef0dc900c607f91f90061170e10380c70786023c03c45b98bc212d222cd18d228612747ff43698cc607dc5b742d18c56366215dc2bb0cb219748b542bba2ea198c8b6423b88b212c2110c137042729540d28ae0826f10cc20e8a40825f04e48f040b19f9a4b0411d409b8d2e026c05881370d260bcc446812e826f16b4097cb5703422b6a058c09b0d2e1b3c5ab81a1049a2b6a04dc6bb0d2e0b4409785b9079204bc110883b06520bbc3498355060a170c183809b0342225c5718aa7159610440588ad309aa2e0c2278a7f099e0b8c0e982ba81631bbc288869f06d220244058757234a084c91a81370c12468c05845c381360684384422186520bbc0d081a300921c5c1a181710b86280c0928aa903fe01ec11047178346068412689cc8b730bbc19486970b721a4c1aa83050b5e1c5c38c812d0552113c34d842316be133c93e47198d261c5c358c5af16be2d443588b4a8e2f026c53545b98d2e012435d89e304a62c22097c5b9034204bc04d8ae10deb096453f412f8b72068c0d08329139a093414b8a55034606844e680490dea095409746f58092095450045b996ba169e12c8afa8443295c2d386ef064a185411042d18d761bd40d081a305a216e4561809b147116e63128f1d0346068417783290b7220ec3a98305060e3f3c384c70715a60ace5658a8915c60acc55345b99e3a2732168c1a303420b44561809b0b710b4636787091e3a0684177871705a22a2238bcf1d0e1b0684385c25515c11c2678e81a30e0306844e645b9946a09542dc409981fa01ac04c46f58d761a5c37a8b4705de0ca478e87010d260d541828307089e3f3c383870516bd1c1e0968db28e0b16bc5358b4b16a2105c14e470185de153499882ef05a22d7412a8b088deb2d1c78e86f48cab01b432a46ff969618f45ae46f593c61bce0d28a6a84432114426879d0ef609c468782208577421c83690990cfa401c0d442b3864a07fc377834302e2132c5f9869f108a212c3ab879d0e52084c15982ba8d0f110434345bf8b7e2afa361c06d00351aee60882c98d2e1aec1648b1703421b0c4468a8c8dab144c11f842d20011b0e58b81a1151a16b63a983050da90b263618f1d052e0b240d18a0a859327445868b110856132c1788b130b5a0b241f08afc8dab0bbc6bf46cf8a9a498235dc6970d763122361c6c30342068c4e146c394b606944e846bb962e06841268a8c8d2f1a5c6af8c108d7317ac17185530d6f4b0c37546b58b0237ba34bcd5f0d2e0d24490832b0c0a0d5403286cb18ce2e2c62784c50d82074c0b590968d2f357c34b8bd8849f0bb412786048d2f09445c544718d2e09fa205c40b02be059423846b188220a72357c2e325091a663608a208b9b14ec20b85cc8d0f027c314920f06f917fe2df85fe8d072b3c20e8ac48cd313142658acc8c5b332c3608c808bcb10442a945db8a762b2a2ebcce50c7a341a0e2c09f066218a40e245bd883e2b2a200c4cf099632aa16dc03524f10856220809f0c5210041be421386864a92108c51704260854108878b0f1a1f443f582da8a3f0c2c3cc86e889bb18540418db125bd104e1968e5e881f110435a438b80da05941c5429189c21a9408a82908813050c718411185fa0442180c00f15c90b461c9830706720d52069c0d305a10a2622887ef09450716115822d038a0c1c10181db0332065427c80c9023a16320dcd141222e39148ae41838a5a176a000c0010c4a0004343809f0c5a0ce48e481828003000470980010d0e18340c1cbc31a06096462240018d0e0004011c70f06ba16f42eb40018d32340c000931b051100063438b590002023403d924d15ba33446808d031922299419c8c6d063e09cc170866119de14b4011870d19c20e6c0c18c450d06036c05d82f70fb206e48a38d6c830708046ec40238d0e493456e8c6d05c201ec139866119de14b418f8cd10a3e340c19c8609044633842f287cd0faa1e4c3aa830b030633e408984d508aa167424540018d0e340c000802323ca0a22000c0010513311412c8bc280471a1c180828904020d1c2b7826f0022137413f91d900450a266488c6d05c209cc3438c45249a2b74636831f0c12334428f8d03041e33841cd8683077e02ec20984090fb247ec3c387cd106219a42f292a7081e09640be8aed05111ab6334869da596137a34cc68706721812349c70f232d1a1e6048e9d0e1e0cbc343468d89aa11540a5468b818e4c4a13cc279023e4a0a344c7210f260afa343d18f188a09445e14685822a1a8c93583f88d0734e4622467f823a0aa2337c3f9155a19a21b2c4c706c9163e251871d1e3d052e0a592e283731e1c0dc872083fb163c34041b983fa06e21f3c535067646848ef806b07cd1836100860c830f048c0c34669863e3872330c31f19f61a8c3a8465b99f6473c1fc460d80560d3c306465580d6006a0dcc339037104a63ac8f1e823b0474094801a8ca314d48dc92dd145e3ab4491413f89aa04fa16dc375099a35ac16d464b8fca0fe21e5c1710a82130422883ca881f10942f4866887b3145c1df840f07b1191617292e68c8301ec1ef463f8e2638b214cc299073101862b580611d6215ba2edc3390e1a)) (q (ReplayFast.packedGroup 6 0x15ca00ec697003a319a010c03f008200ac34b811101ae1a340aa8c3f06421bbc56d8c8d18064d240b7802082ab00fc01586970222035c34682bd0a261c8c64380d5082e31f2088d30b02aa052406282790d85035e01f80d702221a3467f41118056035c624869700822b8c6728c950a2a09cc3608111037b1e4415f8bc8822320242e68cb881af035c70982b3007e00ac34b81110056036c490832f05b2323460183f3177a01940e4871a8223125436582b3007e00ac06d869700820cbc1f98065039204440b78515063e05d46498259172905d6139833f098a1b040de8147181605d45e341bd867e09cc5fa8baf02eb07fc0dd8de10d11051e19f82730a72107431e85531d72429440581d3199e2dca088c71d1511035e709802b01ae04264908c3e81af00ac02080638a721a5c5468c351832311c28a841d098a1b041708553170220342f591d4808f1c8c63f403f808e018c01f8c3904a62ff2023c063008e2922045c42b0c5d00fe0238063007e024c159808b149233d45fe8cd916f23322045c093069e05d43788a190a6a06f419d811b01ae081c18c8b9f097e0422040c4f90221018e4908063008e00fc0438539097a022c34b81470101061e29c8cd5192a10ac27a92c325f50206287846d0aa612ac4058a57181a335467287cd01020f6465c4147807e011c03180871432044c0458697097a14e4287846d026f0ba42a9408b88a212f429c850f056611b42a9880b0fca022c06684ab14ae303412e8bc8819b0acc5ec8c5f18ba0ab4639408b869e05d43788a190a6a4c5c8ef81bd0676044c08d80d708de081c34d8319124610e419a810880c7248401f80470a66143c04382bd0d4e114404986970116018c366811302fe339430c841f076d018e0318a568117024c34b850f1432044c04580cd1016154c09b841f0c4a338a066c7e50c31022e28786250c3229543f281370721018e366811302fd011e023803f0082018c38f4047811600fc02080630d4e011c6018cff19be0ab46654047808e1a5c02080cd028e339431881e7190d051e0c380470d2e01040a3845f04a22f22066cbf119aa330c31881e70199061e023804100c6061c61f408b807e286498b91df0236022c29b81db08750ba695f8618830f30d461586271891051e606845f17e1033664082ad1929011e3b482e9019a13bc27d81470282011c2408187003513d6351853085cf16f44e642c985ca478a0e5c2ed05cd00fe32582c90c96072c8ee8669034a1c844908a4b0a72114435c8697022a05fc367803f146e13d438646cf834a248452586970d9e14e438684110cde2872367c66f14351ae63258669034a1c8415986b9007e1ba235cc64b0cd206944908a4b08a21c841598a17022a05fc36781cb23ba192c33487211b921ae2392c2b315311c8e26286308cc3020c13982e10cc1192e3258723124233aa391c64b0396125438fccc917fa1a9c66c82ad19ea384c679825f1771192e0e591dd0cd2192c38f8921057a300c6658cdf219a10443a7880b0d4e154a38fc9210566319a386c4bd0e3d192e386811508a212f40bf8921057a192c40585530e4610a42088ce31c263392391ccc319aa10747098cd28cd3072c4908adb097a15ce5618a8915960ab45718e130dc9093e3608aa6839715cc33481a5049e072c49084c514951c860d284bd0e33248452541cb8cd206941278a49039619a40d2824f05661894374c9211496114450b811502fe295a0e5c24f0cd21ba40d289211496069429c81ca8dd30cbc302824f0cd21ae60d289210d72292a334cad3049e248433486e91242189417985390566273454c8ae30b7a12aa374c92115b61ba41a4854d0e2f0bb402946e9849e1ae2298c2e10dd1093e298802b0d2e248438b824f0e3233ac67a86a7191218c617086308e3304543538719191a33fc170875a8e330454228817f0cde325238bc9210e3200ac34b8625007e036c03287170d9633ac6448cd919e62ee4360863d09651c5e26582bd0e2e300c1288bbc8e2f1c8c3908baf190e0b7c38b47238cde324a390c41d0e3f154c325880a8e3300ac61c892100561a5c1278c3f0cde3062298c71900561a5c49085310cd2093c569862b1511093e0158349049d18ae56d8ae3154e1a9417086c10c5514c60158697056614c4312832f1512036c97a803f00ca1c765658ae114fe2a9c31e871b8376074c806471980562a320c0c4bd0301008619f8273004119be13982e10cdd1c5e139866e8e0f0bbc92b45ff86520bbc3a983050e0d16fe2ff85be8e1b00ac34b47098846105c59d470595121b9653f825f15c1072e5208a0314aa072c52b45ad882e113a159c32905020bbc37282b2859329240d28ad2856716b419482ef0ea60c1438382c905661c1422746e5a4ae1a5a367c1a514ad0b266af82c88d73084c11081a50d27098c53f42218a7228844f982210d821ae2164c2b305921a4c5af42c98d9e0acc5ae82812636095416446cf85021b3c98d86968d9f0acc584462b907225822dcc5c30132032c36142b38b5a0ca4177931b0ea6181418282b30e0e17da159c1a10b720a0415982c88bef068456945b98b720a0498d82c90d26093438645e184be29fa2dcc1a1049a2a222d7c1a3140516ae2678ab48b1328840d28aa688ef202c8d28b5f25be2d1a152c5ab17e1047608e82a487cb) (q (ReplayFast.packedGroup 6 0x66c00e82b30a9a049c97786350e2a104c0de853d03b20c0c0a385fb047d051e0a38bc68607153438a85fb179208fe0dd885d20b9076600e82b3089e076436a8c7083b331bc19f8c5a837b153438a8b27168e2d7c30a843715f5051e2f18baa824f0acc00e819b0a9a1c540a381270a7a18e411f81a1037a06ec0ec423f8d421a8c67a41d99e6e419a093d04918e631c411f884f1002049c01f41478336153438a82b30c7200740a3844f0bf607645af86a1231507fe53b8a7d03fe29c20deca7b14fa1b54539401596be29ac5a88b2f15f6045400a419b803a0acc19781bd0c4a3724387860506ba0afc1ec819b0342099e546825114fd066e0cd8b46837b0f9c0de826703422b82133c1bd0342099c197830308c22a9a181cad30d4629fc17492cb24d9099e0de821785660eda0dec01d0566085c9778a1923be2c9c089807b168e0c0c5a682670379085e00e82b3008e2c9a0cdca6b16a21984597404794d62d4457d8b39022a0d92010c2b30042144402383dd0a7a0fcc0f383cb08220ab41f083df08e633ac0b8819b042e320a1efd2df108a1e440b883df08bd104667f83f999ea0d3464a43cb8a7a144463992df07c2212c42787e718ce0f2c63143f3808e00841ee81a10a7a144457183e115a64b7c42587e7109e0f2c56d43df88a2066a1eec047004214441e4801d08ee05bc5a543cb8dde1a7c1e5433f8bc6097c5c4419ba5be21143778c13067d011e00e832f008e3724387860506ba0b740cd82bf82ca28620cdc2b303360afc0d08adb087217da15fcb5116ae0fcc535419b8d760edc1288ae8808f008400e82b3008e28648ef922d022601ec14e819b19fa2864089851119e61a8c30c87ed0e5e4ca45e3419b8a22184c214825f0aa6202c3e687e507ba13a415f819b17610afe30c8bb8853b31c412f8b8a837b1444309842904be154c40587cd0fca0f74274819b15e5011e02381a115c206842f04047804200741598047083e0074208801d037a3f2432d8a66837b14e4288842904be154c405874f219a2962023cb2304be2ba2010c01d0566008497781bd03ce31745a38ccb053a011c663429d869a32020dec0211432044c97781bd19964bbc66492ef0a1e1a8c30c87ed0e5e4ca45d541bd85664bbc62e4021803a0acc1ef83d9004206f40d08b50837b045435181a1037a2d549a4884b0f124ca457a41bd834204540c08b5e80432b4c159801d07be00841ec86a30c7206f41768ac3081e29fc15f84a6837b4124315402185660f7c00e829d07f2068400e83df05660a741fc853d209200845688acd0d060352010c01d07be0acc14e83f90a7a008456b8ad9095610745634021803a0f7c159829d07f218e41a6802105da06f2236c2e5037617ac8108f8721ad06f6351854d0e2a43941728a7e804341245528c93004210740de43f987f210465a6825f15e50fe620883f9083f2d4c12f8af487f3045429c818107f22d6c3f2880b25f610b4227441194c6299c53485390daa297a14ec29d0342412454b8a93152a0c945f9884f1002049c548429d96462c9452e8b1f163a14e414e841d16350f7e00e82b3065e0f7c312860518ba10440d08a9d15720d3455d441194c22cfc2088b3c87bf107c0d083de88bf0c2c64443df883e0f7c197845f08c30bb492b870b1519117e5698adb08730d34553441f87be00745358b5116ae1046351811507f21fb4397932915f50fce18e866f0d0a06ec57543df803a0acc1eccb27076f068454c41ff84e61bbc18e84e10d4a2114425879d0f1207fc1748a6e87230dd46ba421789d205c496f884d0fa2212c3c488450c2a0c94377834105c209cc3ad93030f3a118410b83de86cb1a8c17285ef0d3a4ca21a6c6a305c2147a174c31d03760ba219fc59125bd0c0e59c80278a22108c1ba84c90606202c2a984e709ca009a181c7cd0fca0c0a19ac61119a90c8e5f98b2485d30b7c72842798b72050e0a18278857f2a640dd8a7e844300745844175837640ca0a3c01d028d049e29d812682df14ec2f2414785662c9a085c13302ee042a01fcb1b03422a4200ec147007e007414b89210699007600e8719028f00fc14b8147003a05bc2364147803a051c0ba8515034a0d2429c82b3142e03544088a5682eb0d2400e8147056620440ba41c985662f620dec723153d05be0a3862502de007415981a502eb14e454c8ae30a260b9c06a416f803a1aa40a382b30c4a14e450b8a5709fa03520aac07f1471051e01f82970692153438b8147003a16220a3c01d0e0a14540d282b104261314110411185c21b041b240d78b3e27ca04ac519023e05b2020c457073d008629c80d51549007601f868d003a035c00e8041004200fc15981110a72144c6278c871902104406a401d828e0104010803f0d1a02541598adb003a300c66585d919bd051e020802b0e461a5a06bc11119190106020803f0056044464a8bdb1832384c12a8c928083010401f868d19fe300c709802b19fa095408440418566010406b8bd9181a0c7c015814681af010401580d70d2e09cc19185150a72051c6248ce5082213143608553037a20220a3c697008214540b782b1092a1b2c01f8095056614b41978e1301b6018c03292f502e9035e34b80410a2a05bc15884950d96008466a8c2b1c2618b42628cd301b6330c03281468083008401f8095098a) (ReplayFast.packedGroup 6 0x285a0edc01d0336292a04ac475012907662fe8014830f079c0c341c585fe4c820dfc0a50029066e0248014807f00fc1794061840201820b7c513007d04de7168014821f093c56d41099ed63c8424e8f5881ff096c130826316c1032e219842b1685032609b8b0881373be40be8fa880cb3efc0f88fca80c7076c0cb40458bd6043a01fc53901a9007600a803f019600fc00e801524ba113c63e8c271242036c16186cb195e01945d086c1096500fe00e809b002a153403182010c1a0cac92e931b007e0e4c0d08b5d165e01145934063803a018c04d80c9021206842d3404583422d1c2f4842d099e145418f82e104e603fc3568b5716a214b426a8455008a1a6c3768837107a1e1c3e68801051a154c089817d09ce0d8c24540458a5a123402284888213026c0d08b5c8193068458b4063899e005492e801d013614542a68921069238b416280db057a014c38a80650bf6032416e921900c6042421685e90aa6203439486ed0d3620a4222915904724222084cce3192633f45e3838f0bde074c8414063813605ec031810881971834227401d8196113c00a802324ba032c00e8921197231f43918cae8197032c00a819b037e05bc04d81a1099e1c245a3801506560b443588b2716be1d4c177812d1a3249f20dfc19b0196026c0d080150502085438481bf09b62d7a0dfc2d1037d066e4908015003a0a0410a80cb01360b14059819b1986136c66a419b857a1454211819b037f14542678553101646948e18ce48337136c2e6880923f6101c1c78cfe8197008c00a409b802a075c55a8015019605bc0cd809b15964c6c6e48a9909b62b8a04dcac3089e032c00a851108462a345658a7f14d649742f785cd077e02ec553880d0eba0b8c394809b1532137c26d8ad30baa2b8a0cdcab5002a032c0b78ac31242005400e85db019614442118e1315c6035456d416f8c520df40ec8687013e11040b79155038a063e07e83c3244d05be314837d03b2027c3a440cb802a1534065818f15c2032c00a854d02de063e38a8183a4020c1c1fe416f8306032c00a925d02de060c0658ae30d424d244258a7f0e5216ac93641838196153438a835d05de2a620b7ca9f154a136c54d410f898a1b0435b816e819700549268ae10442085c11f801504020e4c0c7924d24ba15342df826704020e4c1a392512636497429681830c121c0c05f826f037e043c06380cb033606cc724854a84cf14f45698aa714fe1a8c26592fb258649b211fc0152636493454c4217802a49345708015042e088600a924d0dea2a3210bd24d24ba185c535414d85d60532108c31f052107fe19284dc8117022c25c401f802e007a0b7c51102dd076610a840e83931aec607409b8502026a087c10f08e1066e3788596803f007c2404027951a18f4565401d8c1a1a5a00ac027003a00540d08b08802b009c00a82971511009e01381a1003a113c0cd81c903b2005426d82971595076600a829715c5072600a82970e49066e0cd8015052e372413341bd81f234b20cdc027002a068414b86e4826f06ec57d4027803a2ce4013801d05662c9c5af84db169504462f782e521bd009e013801d1b922c5c1288afa81ff133c2168539258e044201fc715231d009e00e8b5d04be2bea00ac01517fa005401f85af099604dc00a803f004e03fc977853d003a30345f884ab028f108c22740ff83422a22013c0270e1e0d7401f801503420afc5444027804e00fc00a85ae804f03fc01382b30c7204dc00a92ef0a9a1a8c31a8715054a4652013c0ff23be01ec50c811325de00545f8802717c904de00a81c881ff00fc0d080151511011e17f9176807f088400ac015034600fc00e8b50802b0054524803f803a113c02381a3056603fc023842f007e00740a386a3026e044c36692f70a6601ec0cd84e716be2acc5a3419b8992143c2a984ab10160e445a24137899204dc5af41478a1e2c941928bf3109e20042e68b1a826f0d6425541278a1e14e409b40ff808e068c01f801d05662c9c50c811306ca2bea066c6ff162d011e00a8a31002a132c00e82b3019a011c07f853d024e105c52041278956295a07fc50f142a28444b0884f1002173450740cd807e00541598a171432044c1b289f2808f274c4f084db13b100fe01f801d03461bca01fc015003a1c044f140218042087498740218986413a00ac4010336007400a92ef03ce3f0c010853d007e011c9a4884f1002154c22784232692212c3c486a117560ba46404047802a4bbc01f80210336079c1598639003a104c18e81711792335464a8cf503760b941a082730d46377417c8211089d00fe00a819b25de0332010c01525de066c00e8b5f0ba22d1a00ac19b0042007400a82ed02a20d1430282fd06360b5435e803f008e051c22e82e5034229fa023c01d033600541a2802102a20bb4302831b05fa0b5435e8217007f0acc0238ae9164a2c7458c83230d3e212c39480fe802b066c00e8015007e051c09381a1037a4d2442587890d420ba453f41bd953a0ab454f41278336049c00e8015007e051c0b88021088206f40d08a8d068609440ff41bd8b720514350934910961e240d08a7f063a06ec17293290516044c1389340828f0684571403f803a066c00a9049056631cc192853d003a0acc01f880b234a2fcc631403f8aa616b401f4015a0920acc00a8b26824f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a60b8801d010e053c0744171814201bc00e8087066e05760a7816700ba468427886aa824719dc2b840e980ba12d206bc01b01b2091204ec0a1066e46840c28421027900fe35986231bb1007600e83330e0e00fa00ec03f003a027406b80e9142e31c41308bd881d300fc00e832d068e458c08d81231efa02740b9820103ce08c48ec827f0a35035e14b803f003a05748b18113002603a40b883210d42035c6448b5104e60b843c2830a82e30fe45af415da2c60d1c14b809d0e222494001930124a23ab40b484e281d3458c0898297013a4cf42f982ed0c7203a435080d719e62ee42368bfc81d3341c5e48cf501d2303200ec17f002a00fc24a832d052e079c00e8dc918d618e4365812700ea057472f80b5037641920aec015007e00746e48297068e18e4635849503ce0cb4365812704d602840db8415093e060209bc0151a0901d600a8bc2803b005400e86f7052e31ac01f832d02ba397c0f3813700ea024c29981810d9a044c12e817080eb005437b8c6b026e18e431a8beb20be31a40dd826113e100760ae81e7007e0d1c14b8075012600720c3c01516b1007600a801d19dd060600a8a1f14860d344ee4075802a01d43288a4e80eb2e1c38a8075143105760f3803f065a0d1c0b98201014249442b78b8702ba0c620bdc019249236620aec2010e2a057450c4171802a035c5d94137802a0c846028b6d17ee13042298bf281d31a8c260824a816b00546044049a0123caa01fc03f016a2a0c60880b5150600fc50b829700262a0c0f38b2718c6012462740b5802a00fc05a81c914122aa48dc84ef01d2362c58a40e9802a09346218817186e1a7c26086ef2372143478e8c29155201ec0b8854103ce305c2c78289094603a43f88d75234a04da05ac03f016a0d243a9817e816b005414b8cef007e079c14b817b0156005417784950d96049c5c180b5165a16dc57b40b5802a02d42c78c9082f700540bd8c6082ff0054636417b802a284c6268049164105be5fc86110c1e2fa20a3c015192100fe205803e82533a9c5284075a3be0cec29a817300e9035600a8ea6807f00fc1a980d4807f005414b8281007e1bdc24a8c6b0c72079c36581270156039c0768f81028e3c6a093c0151b99035609380d5007e458c089829701ae30e2093c12701aa00fc14b825b19e604a48b1414780ae48da094c11301ad049e06a803f22c6044c14b80d71491035600a803f1d4e035206bc451098205fa06ac0150d42293414b8a4309c21304425872907c627c2065c015188902ae00a8a50807f005401f8533065a0a5c05286cd022602ac52b8c0d1a0a2d7c6248cf5016a032c3898f2f0b1e3252065cd0719ea1304351824b179102ae29986cd01561c441b040c999c629042188ca48157005414b8cef03ce0072024c0b50b1d011600a8ce0807f005401f853f01b20cb414b8049008a34145af8cd519ea02dc3898171077e145c2288d7b1e5e1e7c0948c94808b0a5c06c853f16be312466a8d0719ea02dc06d81710bae0112024c32d01b20a0424a91df14324c5c08d80490e1e087c79781c71b8a055c05b8f391e4602ac09c80c881572f6c0dd8b94809303640248711011728640b2835c8093005406d844b1a0629449378c44808b114428b83bf05ee35b43ff403f807e0114672832d092a477c3878265015637147978157016e2d2c64381391e45011610f8ce4807f00fc672829705020a4c00a8ea314a100fe01f920b19b100fe0f38b4b069a321a00ec01519220d345ac40158116005498d85f3007e069400e8049149601140658a168117022c34b80150656181401f81a5003a0124525804501971c8c510408b811600fa022c03f034a005400e80cb01aa40fc92885f326360b7450a8dc9008903560d2801d03421a5c4f140cb807e069400e80150502032c81f92510be60b7406a8045802a08042a687151caa069400e80150092292c0bd821313e6288451c80451481032e01f81a5003a005404580cb1c5a03563878a56819700740d280d68117069400e81a113c500fe065803f01164c6c00e86f7002a012417985390a26035454c408b802a032c01f8127003a1bdc02482f30d2e022c079816e81ab035400e82e6811700fc04541278312022e00e89cc807f007406586f7002a0124179920b014202940a381270d2e061c08981810116144c00e86f7002a012401f4187851e4bda0a3c015014a032c0a381a3030e10ac5a34187834600540528b4703460054905818716a1051e00a80a5003a28e40a38015014a007451c80152416007452480cb030f005400e86f700920bc41794137879a1be2093c1b70029032e0ed81a30196049c5718a6b0e1e04da093c1a301be085c5af8015037e0a5c0db892119ea1a5c0c380868197076c0d180df0a9a032c5718d0716be076421981bf052e248462480db072a335467a844b19ca0af404385d706f2114473b83bf1ce61ffa065c1db01be032c34982128197076c06f80cb0336021a065c1bf03b6079c29c84951432044c06f8015052e09341bb86a7019606dc35f86970aa620248fd8221047e049c679423f892a1a9c29c83770aa6203439486c1024e1abc5dc42219926187c64040cb892a1a9c0d18b510196049c59341db803a076c52b89cd042f087c00a41db83b6007452b89cd06de28640898495052e09343538a49024e) (ReplayFast.packedGroup 6 0x47c29181f70e260d1c938814326361364081848d09161ad42d986b323b230b208fc34703ba0d1c0a1811f025617c46cc41f7868e0d6c17f8143037a31ec1ae41db8c0e2d5a0ddc6a315a105562bc934c82870d1c0ff82ed253640fc0ed821124e2055441d8f3703ee06ec951868b028619520ddc639043e2f1c17290210376302a0fbc0771e6e4a6c8d98639043e2f1c172902103ee4aec86b421f8d421a8c67841db85da07fc0ed834724e240fc16941db85da087c10886a10ca607fc1a3927102aa1af481f82a50df6212c39482c903fe40fc1a3927103ce076c5b9421f8ca607fc1a3927102aa10fc176903f048e4a8c10f4247887e14943cb421f843e174c17082ac843f194c3638579090e17d4156421185da07fc41d903f25360a745ec41ff907605fc41d836103fe085422081e7069a0d0403a80b502d206ec108827904cd07fe0d18341199a497405a81e70682212c3c483210d4201d40b4821f03760bd40ff4245848e4b7c122436180021c54851434d907605fc172807482231a8408886fc867f149c000415585da055216ac6b52521087e03a8645016905560aa834b0d16087a169cc0d04be2f220aac15506b90a2e0fa81f7216505561a581550b86087e204865482ab20ec92b832b1e6e0cbc1b081550e26087c169884705150b4e92b832f0656055438982a48487090c16992a117510b4e308860f16c9090e6698b6f0c2a2f1210fcbc716e60d2c75581db94fe2eac5e4833f175d05561a5925706560cbc75581550486084c10f820d03c2076c19f81c885170d340fa81fb20ad090e41d834b24ae0bf4169824306560cbc0aa836105aa17ec79b828b069a11141b14155a4ae0cbc195836110760d2c17e82d304863cdc16a86750ce2055403a8363069b43540fb901c82ab055441d834b05aa3cdc1b180fd006a00ac0b0844f01ae4a4c1a6436382a207d400543618cda18d20aac213043e18540f0407d841e01f40aa435986b23e847d583b31f510d661ac8fb1074a3e921acc3ad074e3e8a1a9c35306b245741d1911686b30eac1d3910286a744b487a83b1228107960f28564847341cc11c90e085031194140434d869a42bc85883b521650d361a690c30762432a1a6c3b3075e43121a1c65301a90d060008136867f1484041831e867703345d780bb17010cde2e385c1230d056e21f815a820713c408140afa55602ba19ad081212e12747e843339f2e05f47704325892e12647fe43238c3a2ef218fc60f0c9e14aa18ec4f308690c6e09e8796863314946e892b8850f0a1c22740798406023403c83c50a850c2e035806d01f603e42508654861315d461743038a8a135c1f540c580021c52040c0c500da05840b3816b069210ec1aa8199010214da0a0d1450cc644f2062c0c50ca60504000871521460d74201804306050a1e20c8425050d0c0e09385fb23190be60a08060818b4b8c0a580c508b6195217bc5e923a1050697089d5018a050432a42f18bd62ef2174c145023e4d020b7c16f17f50b9e0dd817e842f067c10b42e18aea368a03ec07f00fa2b0a152c2a505c2184c19a42e18b8a334a168ca850c222b02162c58b15fe18445a242c38bf22d0a15fca870b962afa15ec01d010d04e60938147030e092c09c80cb03a6057c7e942b39de63e9431b817d049d0ab61b885510cbe199c8bf429588b64d042c682fd04510a4e1d79114837f13ac2a881be8523057c1c541e380d6078a140c3b30f4e1fe41404015802a363a000c0150001046600a811880870054021428f802a31aa146c0151a010a2e00a8bea851300546454287802a32fa140c01509a109fe00a8ce684e30054551426f802a31da135c015191d099e00a8cee84b700545ff424f802a2b52125c01519f106ae00a81aa848f00545eb4245802a316211fc01518c908c600a8b02844300545fb421f802a2db210bc01515ed084e00a8bc0841b005453c41e1802a2e920edc015177d076600a8c84839300545d641c7802a30ea0dfc015188106de00a8c30834b005468141a3802a33420d0c0151845066e86581ed20d901ce03980f51c690626054828682f70bec7c5417382d2067c0c34171848e086c10e8ed282d3005456e415b8a4a15b209dccfd196e324c67186c1061104a67fa81911ee1048e0918b1d0d3e2c92091c6a10b25035e06b85a512b6435c36d918881af1a6c252895b22e21b8486c40a587d227b204ec2410969018600a8cb280a342348b2915b1fde0144880404b814200740438921066e05cc0528201068e079c928856f012206d409180610096035c33691d30e6a08a404e82950631012e1a3850323b204a48e9804a825305cc5c387150632056c50c4123814a494481f81e7066e0d1c10080a1003a021c490817309ae05a40028a190e2a0c6406b817b04fd035e2bc85810b350296052801d010e035c26b85450a521e5c2b287130891046e08d8bb70d422e1208dc69f0d462e2206bc0a1014a035c09481e7018601bc08d813b204a13fa08dc005003a021c49080a50252079c05580d70186046c694833702e6006434a812302760d4418c80d9204a111c340820d1d91048e05081e70186073419b8eab060e03a609180e882530054094411b81ae02840f381e10186073409d816b01d300540778bc281af028400e8087124205c404e811b01d2035a0c0d28d1f81)) (q (ReplayFast.packedGroup 6 0x119c035806d03be365469583470aea1a2c1c380410ca9019679b81a903423cdc0ba81bd0402168c0e8806503d20824199824e80cb019476e90570932087412d41bda10607a4819417581f603d42d181750015010e0bc822501560bbc00a8f37000201ac03a816b0d6a0b5469583a10352010c07d80f50b46002c0d28175840207a4841404380ea00541778f37044a02ac00086b51a560b540b581a902f212a403583a1052e01b40af816502ea16cc23d838700861a440de85c303a5010e02181a50882168a0e9c07f0512093c0e381d3066505d60d0807f0566096c11f81e502e905e611280ab05de005479b800100d601d40af816b02ca05e4114822f044e1ad4118921704ed08c635a9275013908be31c828f014f029c1fd42299e6e000416a8231051e072411782288463119c22a839f03a908be79b80010c720a3c11681bf03ca08bc14d876d229908be1ce912a845b414c0f49094845340ac0f4907e844f115424684ef08fd089603a801504ba02d2111c015016900ce88e8032843f433c85a81e5218101862f6806084370ecc0304219884e018210ac41900c1084e2668060842310c4030420d87620182104c4c700c108161d6806084070eac0304201875201820fec3a700c107961d2806083c30e8c03041a5876a01820d0c5ef00c101fe0d281a080fb01fc03e41d989ae0c6a0ebc43f0631072e050822e839316a491d41c38696072a0dfc3af00c106de083933b05e506c61828db2834b0c947f9849d22e106867f29131093645020bdc17b14a9062e2a281e48307106c0304181858a0b0a03ec07d17e105ee520863d141505768b68ff322623db4595917082770fbc280830a827347d42b281d1166504a600081290672000c0929271060e03ec1af8226825300043888c7b024b0004388835c823b109403040a1867e149c050401b8072017488e80e5073a151426b811d066201bc07e92b9034e110c00d830b038601e4280822d00661c0c06b411d848215d46fb4111871e0182074c69f09ed038e34c8a4a8127024c03040bb81763b5c10d8efc8177086410e9034812702ec329802b069e03a404992d301c602ac04586f7002a0bcc3658127008a0e3c07682db1dfd038e21e852501c503a6490829881c7151c1a78e6b24cd02ee104829900562754055862505e6049c3658045071e039c7b140a18dee022c1a180aa812f0dd40304091812e462c048919e812f025c36886dd22f9025e8c686d322e5024636b917a80c3113c030840b06220d2455a8cb9012215f4389818b17ca245499c8c9d1956214462b4091996e0be4940408d9d8e3b0c24c8eca80a313ec2b2403f8f7e3cf200ac075002a01440bf4015865618140468015007e2484048810701560284137809703b217bc387841b0d96049c2fd844d22b9028605582df04ae0d24083832b0ace06dc0d084c70d8217bc20d838f0dd60ef41dd409784de09ac13883210a42131c088408d812200fc0b980aa80a3024401f80ab1abe05ca01fd25d007e0bbc98d875300d6077c028817b0362069c3658127028e032c2db807480a301ac01f8753060a0bbc1958051011a089408e4051802a014433d86770cda182401f8753060e0cac7e7859d24ba194c045931b00d6077c19e83051abe0bbc0008091044e03f4050809701662af4154869b0df221143ab81870736064c09a80bb02da0abc26a8fcc8177113c0b480750176038c0f781f11d15038e19981fb1bcd02ee3a081ef03f64222050c6cb024e03941a9844e812f04b4151814700ea032c13382e30d3e08e2028c0010e2a005201fc03f239a0d24183832b24ae49740008091002a01ac03681df030201ec04f80fb00e6025c11480e9034a3eec0778050812f0fc470581cd017649cc0d28287037d00fe0008015007e1c52028c20d0426072410881e0807f00541a8803f0402497409d403f8142025c01f80fb017500fe050808d012e024492e8215002a00041a8832b00d603ec32a816502d62e0c0af80730876061c01f8677052a1b2c09c8074807f038c111866d20a209f4227803f08ce0a3c0948051076a0a4a071c2950d024ba4071844e817708946fd81fc81430cac0508e0f045902860b58203061a028432a845b037902860af806d042a08141018315061a00541a880a1017603f40358655037a037427c91c08177497409386cb04060c340488015000205a433d867d01ca08ac6f5823501f219540b2843b2506113c147835902fa3c6a050c203061a13c40de409183ae028414b832b00960074126812515520bbc0438091034e06d400d83d707da057200ac21f002a060c0554015843e02ac195918f01960cac797814706560d6c1ae82ef05ba463c7168f2f060e0c140008169030e05fc00a8045026e09cc23e80bb0582099c12584d505d234a479f8307060208c4123d28d02f508c602b81b0843f037c10f8e2d02e5087e8cb804a842f087c63842118a420c7a045c13704220694011821701162a24197870f1736067c118421784ba022c106832f0e1e2e6c10b408b8e1e022a108c207026d08262a4837e840f000405541ff8402050c1a3931b027734b403680f50add04ae365813a823f04ac1a3811f05fe0d54103830d09b2040c0dec06b052104ae08f820704120c54189852303ee10fc2ac83c70a16115c32a411f823e050c1a381bc823f) (ReplayFast.packedGroup 6 0x5760fe8f5f1dfa3eb48428fe713b600b403881af02020d9a028c0df1ea63bd48778fdf20fa444403885cf032207c4409401b848215d407280fb00723c9c0e6801b034e135c028830a825f04bc0ae913b03c2455a0aec20d03fa449a097d11121de080c87e40a982ba02a4097820521dd0576884916b03fa44ca0a7c2110432334a093c127033e06020a4c19116a1001e0c880070ebe06aa09ec1911fd104e61098b50826f06ec54b41338a8a123c2418116825f02a4888412b82c606cc0ef4093812633f2093c2bf1512184c1684109825a16ea079c0150bfd02a610d81e52275029e77981e51e1501fe17d92f08097012c7a78f5b03fa3db2025c0191e96086c7ae401983ca08147a8400d844a007400980df01ce03b4025800d003201fc046c003006a344203fc00325364aec02f8ecc8033004c06f91c4801b003406f933e801b012c0738225003a0064006805700fe04cc177929b06ba1c442fd8f491b0e3d1a03fc05d003a089402580f301da039c00981270d96029c02c80df02120234054843d0bf6017c03f4127829e4b12053c0df020e0156001835c8097089406f832d00aa2a0c0258713014e0d1c0018354822b0adc55340ff81fe3bc40fe8ef881ff081410d8eec81ab3d847bb81fd1ea902567e680d6803b025406a80f1002a0072078c32d02d6495a06ac01302e503460bf86a1026d025607980ed01ce05ac94d85fb09ae037c0b5835d020e1c442b0816109b202548058f6701ca3d6408481fd02aa48ec7a640959d923b947818ed100ae025477b81fd093a3bbc7848155247502561d08fcd0dbe3c1a02fc06503420bdc0cf8a7a8027025400980df00bd033e067820503ca445a067d17103fa443a053c0ff014e2f3c12e8b7e814f094c12b8b6e812b0054009801d816a094c0654013803a004c06a40938d82324a009c013007b000c81f401d81be03b407980f1007a024c329808b0dee0bcc00e80150255024e01e80f301da0d3c0ca809501be03c4329808b0dee0bcc00e8093024e1b2c03980a6812b025401e834f033213bc27c8195019e034407887531b92070c6a2815524ee0b2c0b3818d13bd025601e80f101e603b41a780df002a102c3a9812b022a0bb404a8f3302d904ae0a481158126049c36580ad014f111c784403d8c7e004e0988013012603c401e854724320d3c0cc813102c204ac130826316e5004e07880a7002612ea053c547069e06640af929a8027151c1a7819902c2004c06f80ad01e603b496682091e01026e22185fa812305f44df82e3138d021e01d8493070d0156294801d1562021a019c33303d63a2a001c2ef02ca01048b1815f25c205ac01085fb00060c0c019809100c2015404d8a99014e084c63140a78c723ec48b7817d02463c2c84f80350c85026e02080210bf6000c019809100c20c0c177816502d6057c02a863922c6026c56986a3042645ba04dc041004217ec00180330122018418182ef02ca05ac0af80550c7215148b192e105da0b7404d8b51191233d435085210f2a3fec0cf817d032229247898f77257201ca04dc11504263ec202ac523234e115402a8490812300cc0af804100060c0c177816522c60bb416e809105ee2f2453f8b8b172a14848e18795109604543948bb907721b9a048c69b234e046a019c021178e05ac0af804102ca458c1778021000602442a2803305da05ac0af804102ca458c17780210006024424783030bf6040c22a80770c72085c80d80a681230c0c2a285fb25c2493c08b8639042e040c03b8bc7034245bc1098a4480070084020815f25c20bb40b584030122000a011c2f103422eea001c16b0082008c20180e5004217ec177816502be01fc04d85fb01ca01fc29292e1036e471417981070c360cbc001856902724c34323815d042633aa011c16b00820084201815f25c20bb4011809185ee06840488bba8047008c01085fb02be05ac0de809b99fa2ef412c825f187e07fc6014023804217ec020815f25c20bb40b5802305e6100c104809100fe45c4324901b03521872048c20900ca0bdc0d0812f172500be17b8a5480471c448d8402185de0594020916302be4b84176816b0e2646ac2b491c5087a062409e80e5005e159420184f903be1eac01080231b9224945c1862123b619e4048829f1495024603f82090342264404d8a6e804303943898569087a062497091c505e618e4010402f808205ac0af8713027a03940b29163235615a421e818925c2471417782ed0a4e148c17986390452008604886790ce600bc1f8824907ea08ac1048021066a264414140918e260242114c16b02be01043898403027b2ac4278813d223a045a113cfa502fa3bca04dc09b03fa07a63478ef083bf00ec0e0838483af075c0ef910103ca454a0efc20103c244320ebd13721e606fc89541c18a4607020e9c20303fa44020e3d04d2066079481441bd81ca01fa0bcd11522de079489f40678a8a040c03381d880a313cc02840af815e075a0bac2f70426427a032c1a105ee2be2021c30705f6091a020c2ed02d601d411280ab000200541778f3702f2010431c828f0342010c8b7802f0459010e109820904fd01060bc822501560bbc00a807502be05ac0b282970086119c02080e500ca17ec0ea88b708820e7c22b85b9024e05d41048045022244e20bac25b04a2071a020c16502d6))) (q (q (ReplayFast.packedGroup 6 0x1141028077023e0204075815f01b600640e88fc104863dd419d917e8033036c0f2820500320cec889401b80f60654036806b010601140ce80fb020a026400d807503a2012c03c802900ee047c040927b067644f410d90f08053020c0ca801b008a000c021802880f307ec0f780bb210616c43264043825203ec036819d008a000c035835d239a0cac1368043060a01e433f4029824a18d200dc07b032a020c04c80fb008a1034001801b015200a4084813b03760d7209dcf371e4e15d42bb85b50396090c0fd90ed1df644fc10e846302dd04260018fc080530654206804501f6026400d806d030e0424115813b046a00a466281bd88ae0c2a09dc113025a04ec834410983763cdc0848f26837702a405d80eb048502ee0fa81fb038d006e1b981631f8e14bc0c3822b01762a2400d81f5255d006e5b78b6516ce0efc075850916e1005600d8014826704cc00a404d809a0052095c12b002906de9628014822f045c00a41b1838200520d7c7ab0029019e0338014835b1e3c00a41ab86f60052057c0af0029062e0c58014835312dc00a411f823e00520d3c1f70029068e0ec801483430c0c00a4103820600520ccc31d002901a60348014832b4ae400a415b82b600520c9c3db002906261f58014830f32d400a4185835a005207bc0f7002905fe8b1801482f34b8400a4173a4e200520b8c797002905a64928014826304c400a407780ee00520afd2bb0029057694d801482a746cc00a41518a8a00520a7c5570029051e2aa8014826b136400a411d89ae0052089c5230029042e2a3801481e71c4c00a40eb8e22005206ac43f002903462b480148197159400a40c58ac6005205ac561002902ce2ae80148157156c00a409d8ab2005204dc5250029026604d80148107005495c800300d2020c0df821b25764492041c01502c643a40d292bb21d901ee00a92b9000601ec04180692172058c045c1bf2159020e00a844301f6020c85681d103aa3f1c85f90bd202a05c411583688107086c2fd90bc80f7005495c800300da080410281e500f6110c0ce80fb010617ec8594083802a08140b181d103aa3f1c29781711e8a08ac5448e8b02b24cd49628fd703221264580407b802a000c0348163215d01d607581290a09019613a92aa80a70d1c8bb82ff14d901060fe9128805700ac06d403f9092073a014c0150a4611e2012c14f004a28e200ac041002a08941039330802b020c0d1802901e602d40328053051a00a41948653011601d42908225015601141038015232e0bbc3a981a7060a026401f80b30736099c8dd8845109e1d5c3968193026a36cc089836b00f60fdc0b383091ace4a1c04e40b580ca014c03a80290ca6022c00a85ff016a21148dd8266816b1f6c0a382670946092a014c22300ea194c032808b02fe470c4258789041e00a2041c0150ca6019404580750a420314427872d01060dac08980cb10961e24014c327028e0894103817f01a200a49814083810602d2065c32905de06c43a940c5879201d4329808b238640bc8dd92df0d360054122822106520bbc910407582d2089405592ef0ca6022c00a80c5109621343f387d1044a02ac97781a30a3a0cb400a8297016a099c0b986150d3e084c0ae4065844a02ac0a180cb24ba019403a405380a6061a062c1890169014e03a801500a6019612880b480a70894055802b019501462b5860108d1009608e814f14a9007e00481a5037e40a2000c01f02be00040b3815300a2011407d80f90caa18140e28444800305441768583003e428c0af800104f612d4362805308aa493c277848d0912009402280c4804b07441768447089a0e0433a802504160f040d9830d060e3a52029c83b003e0bb41a2815f0fe6014c02281e71e65007e851800502be00040a881310a8a135c2af801f05da160c3f9924f022e00dc41d850108b6042c38891eb0cae029422485fb0146015c0bc806501aa04f608d8061042d03560c280d5040a04f20bcc19502f2048c370909e832b087c7eb8f450322048a00fc4d702a2007c248911d2589007e851815f0abe135c2a2800502a20bb441d80f900da160c3f981170a02116c085801f0ca90616886913703fa45ba0afc15105da0d140c2806b0286057c3024185830a135c028418da17a0724856418582a2061425a818d05da0144035814318a64baa0c6c15100cd06160a882ed0b050006000933d030a000426b8639031a3482000c0510002054441d814305da4bac35a81e2831b054426b82eb0b0612d415082eb0afe0b341aa418589a615140a882b9258906060c08003253506060288045830a0a5c0c684430ca6022c0c0840d02d2147405a8045077e410a0c6c4430882068a0c2c4430882068c2218653011614742068181016a185496f884d0fa2099c04b818483134b7c0d14185a54e01120c0c443002905ce13380970345057e17e80d282bb0a14235811309d219040c24051844a02aa026c0a90ac204ba014c0b505ce01d2003c60b000e412c0b080a8800f412c07c80df00521774028804d1eea001c7fc404d83fa0132028c0f91ea63f7c06f8006809b037c7af8fe7000f078c69582330562001a014c0fb01f20144054804d02ce00a2026c04d03fa013c7ba404d9ebe0134842402981be01440ae8f111eea426c7fc8fb5005a01c411b81af020200a494593330179) (ReplayFast.packedGroup 6 0x540338449047601242fd89210072016c0068a5500ba40fc0bd82f7230a1b848b6405d94aa0b845018d1d015218446d68a4702ea278202dc05b21960794859405b871a07f403f4057828a01640ac8151023a00540d492f701461122024c0b9022d00e608e803b071230940e4800100120e3406182a701ad00de0a0865d0cb244ea01ac21b0cba446a019c12706d9007e12a8a0a8013002408e80350066040c0d4800302a200540a5800f82ba017c0174009823a00d40198199009200a40d5800302a20054004800f006e43ea007c11d006a054400a8739073a04740a880350066031405081030092018c00184af096242b481182cf058e056483b90f3055607ac08d4009823a00d40198199009200a40d5810302a206a40318003002a0004007806f267e04cc71a803902da007c256839d001200de0ae80248013002486290891f5e488c052401f82060544257801f25b6026a01ac04900c6000c08e805900ae017402d92e3000200d4034804b1fca44c40c88138806b179c0258035006e086c7ec808b20ed00de7f1908100f206440f98aea806b42b410d90ba80670124031800302a2047400a8495012a00d401c8037000206140b68033015e0274043901305024062057cf9b1f323e741ce821b1f3d021e97b8495013a179c043848f095a02bc85886d7216d02be2f382811dce066c0be89bf01c247147a1409d813a12b405790bc813b0274856839d2165027604e839d0536062a04ed2f7219611947458ad2806704740018095006e05b40c2803525ee000401c804900c6054400a8495013a123c256839d018e033c05d80d100663de4052c1eb14e229dc15b846522e100ce01980a502fa119478540d1850203440be86d91e1d03460fc8a77012e29d40c982f714f502ee97b80d103f21b8c83c81e90176443a068d2f7222e089c08a907a819f03440fc80dd04363e9c0678f9281bb3ecc7ca80cf856e033a068cfb71f2e0adc0f580cf93d22bac0cf8a70818f4bdc06780c71f123e4410d8f8e818f3de40be80c6819f3b6c76e821b1da9031e06780d12052031c81640d18436119482d82b71541033e8269055018f07cc05dc2b714e1027604e80af830217ea052cb51033e27ba04ec003006e061401a92f7000200e4024806302a2047400a809b01fe1b8c7d4903102fa07e44df818100bd026e87691311f563bec232817d14ee0b8c550409582a2047400a806e810f42b485d90bd05023e6a03cc54f1fc5018e0a8811d002a044c22a858507c901260a8811d002a01242c28f2480931efc0e48151023a005403c803b0006021c81990150002003c804806f009206d4031805b1f8a4014045c19103e6022a043c08706e6054408e801500f2000c0c690bb0076003c804806f034a06d40318f4100b642e47ea819120d602940f68ee301c2273a043c1c902a2047400a80790076021c000800f201201bc0da80631eba016c7f28191210607ac045c2b515d5021e37181c902a2047400a8079007644c461286df226d01e601d8f2c80d312d42e981510475005e00b81a500d1005e00b8201037e43b200bc07921f5003e007801700dd020e04181e504363eaa041cfa5040a3e8203fd0b1040a42b203dc1fd03ca45ca03cc1e5224901a600d8205043643a2023c2150306295201fc455035d00a608e810302a200a40ac84b10346177c0b28171013602840ae80010186407c364402980520474068815302e2026c079826c8053000c08e816d02e2026c0a9903d01420344014803f003e006c37081d6807f12b406b40298cee3eea00fc03f00f5006600c80d100d600540a880290086007c079921900f1007e001801f01ea00a431d804724ad010e001815e807f00fc100808a807f42bc0f290b88053000c0af801900d600540a8921900d2000c00f80f500d6010c014401f803200fc00c80fd003e031c035801502a2486406d85fb00d201e616c820900f2453c89883ff0cbe338a03cc2f7206d01a6034807922a208148944079834a080c89a4069a2da44f410091588087006401fc0f301a1007e00c80d101e60054035810b003203f406e806d003e047c057401f802a13e4036806b003e06cc0d8401f80d6005427c812b0086042c00c80fd01ba000c6df801900d600540a892190006057c09281ff0c72006c31a8f3703ae007c156803f0235010e00a806b0216006407e80dd02a24864001806d02be049408f931b02861b2c04982170c7202bc0b180cf229500660018015013a0d7200ac01500d2000c0af81890032090488e8094802b000c0af818902ba00640ca806d00d6067407d80872432090488e80150b0215d403a822b012a062407b85ff0d6500660ca800300d6006403f804501f604140218113030e01dc075815f00f20aec31a87b10a0206f2021c003024a000c0ca801900fe011403b815f00f2010c15d407f80320654001806902c6057c00d407ba176430c0f090b08037006c87c90eb0406441a00dc01b224607f48a7401b83c208348984019832a000c00d8201040a079400c806902c6057c87d401980060d740ca801902c6011400d81e5040a17ec03b80eb00f2444c32c80a90087010c31a407980da0674022800300d600a606d92570286365403f401980da006c0ca8187005201b40ce8003003201dc08f8259041230fa014c1b708aa05640d8401981f6)) (q (ReplayFast.packedGroup 6 0x34007c021008e0322002c011001204d40008161000a02c431c400580220bb40988009000a00340218135001e0ca40a68594801f003c8ad8015805e2842008c009026a004498d86388023000400486cb001a4c6c0089169003a038a008c009026a003400e8a10801b0034004813500020084003800b0286069c98d85b903fe00140a7863902ee004414c80150056019417085fb2426008c029802902ce03d49118016802b18e43658018801b002409a800100420034003800b0286069c98d80150c721b2c01580198126085c8b4400d807a0084004800d002705840bc400d8892009403e8635015a00cc7824009803200840048a55001a004c302832b003e280a009c0010032002407186cb001a00840bd80db0026036405b8f7e8027000c00086cb003200240718021001a05ec06d8a55057a042c0bc83491a1205641aa8f191f7a0cac0be8a0304aa270a006c0190012000c81f8a030042006452a825f13e500260008019000600840728009068e0d5417f81dd002617ec79291c501ce012a004c0010032000c1ae8107057a008400980db0012036410480e71edd0026006801a800306840008009071a04740a88113004e115409f81b702b215ea017c017033e048a016c01b001a05ea000c0210001009e0138135025a000c0164027825a04d4001816d00b2009c01f8d5f1076055a010c02102b900b600c803b1a21009e089812107dd006e0138ae0801705ac0ae85fb005a05ac09a811d00d6059c036800b0f7e058c61292ab24761724155857500564b5c077815d18e22e4c5dd8bb50cde29ea005c16b02ba05840b3802d02d6006c09a811d000e002c01780f507ee00c4097866519a60f4c77982031dd900c608e80e4805f047409a801b02d600b40b381610016039400380df025e199436580931eae445c08c90f48017001c01780fd061e002c01880e5013e0a2c1ae8125244a1b2c1918023055604f488b402f81ea00bc018c01506b900be00381ad0a020f0c017402d82d618141a2814305fa01ac0b080d2803705ac0038373003600b41fb808f0a0e059c0b0802f92b21952016c02d023a006c0728373000e00bc097816b0cca0574669402f82d6057a016c11d026a006c07281e1079e0f4404b8efd02c203d47f3843b02923d7a00dc02d079208340f08373026a0474003816b02ce0584072802f0bf6006c7f290bd020200c4011835d024a05e49128639013e4c6c0c7815a805f05ac0ae402d802a19aa015c02f0056001c016812f20960ab2017c00703920ab401d83890ca6475a015c665000e05a431c802d055a198c015816b02c202047f68123023606442d088491ecd00b632985fa8057001c332915a8037006c101820d1f41006e7d581e11f49005e0748136800f005c04c801b003200e401a8077016a00dc07c80b501aa00bc1c18039006a03ec003802b1e2a44648a18f7b043a0f54016804f01f602d478a80df01f23dec03880890e621cec03b80d502c23ffc0c880bd04b22bba01cc04501aa01d412080d5005e0e0c30480bf0072011403a8015006a03ec06f91871e2a44648a180f900f60cdc7bd80ab028e01c4202823d009e030439e928b0e661ee41cb8495008218cc2c386030b3204343638458808303ec01a80d5002a3c5407c8f7b00e200bc1c19119005a037c107808502fa059c7dc403581aa00bc1c18077008a00d400a80750072090432e80408073035402290470252476a01ac035000e198c03b403580ee198c03b8039016a00d415d40398cba464201bc039230500be03b804523ae00dc04c8039005e15d40249187231a460c0408269048244648a180f900f63dec202811d02c22d247ff404980ee197403b804523ae00dc04c80390aea464413482410083447c0fe91488073198c32c9186806f01148eb857500ee035405a80150482058c2fd8037057500be02291d70aea01dc06a85fb005e02d400a82bb0482058c01bc04d0cb2198c01b81e5222500be01c802f0156006201cc5750af20544363402f8af215d4065811d0d8d00ae022802a802f04d400c4015802e058400a401781e6005a011c023005e08340f0913e805f43cc1019114805300a432e80408047456c0e9912a802f008c00b80390c6a09940174039802a059c05984ed005f008c03989270072005c2fd801502ce009405a802f224a488c78180ed139604740888106805f01240fe802f1ded0126777802f81da00ba011c0eb0c6a005405a8039002e00940a78197023a0af42fd80eb180e14148db86c702d60144956800f05ae3fb489290891ece214c8ac4017802a047400a8167002e03ac31a401782f2008c09491b7002e01d400a80b5026a05ac136832b03fe49748e686c703c60c146568e0b01de0c8c08d9168804704a48db8017007201d40ff86c70046078c1958129236e005c00a80b5124e04d492e816b04da47341828cad1c1603bc30e811b0372080c8a5402380ea484c49382d9004644f40f09112807300e41cc80eb0a0900e608e80148053197487f4015807217ec01c8019124e112400a802901c900e6493867b0cee005400dc38d0012039200bc6770bf5005600b801a801b067c06640018006003408e8151002a002400080391242056402b838d0bf64714046805b0096003c05380e10122020c7d8400d8002054408e818900120e3425a8d87022e) (q (ReplayFast.packedGroup 3 0x1c00680050042003c06d802d22b21b64863400b8012002c09a800d000e00441ab80150c72001401080db005a466a000c00b0022000c003800d000a002409a8001004212142fd815523ee003c0168019016a0d5c00a919a8033456486386df22c9005e003800d000a005c004400b800e0034000800b000200243658007001a001400bc021001e036c0169167016a4672008c0eb00a9002e071810f033e076a003c0030012002c0038001004217ec0b0801125d61b2c00b8093064601842d04017a1923fc484781ef26dd00460028b831a620c5a006c00902ce05fa002c00901e20d1c0b98009000a02d43354005800a) (ReplayFast.packedGroup 0 0x2400980210bf6002400080b50015000600080170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32092 : (runProg 6 (evenMask 217) (s32092,get4 s32092 0) p32092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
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
  intro h16 h24 h60 h63 h64 h68 h76 h80 h84 h88 h96 h100 h103 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,Z7390,(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4811,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z5495,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z4130,Z7598,Z263⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨Z2177,(R (R Z5679 u63 63) u127 127),Z2177,Z2177⟩,⟨(R Z2889 u88 88),Z6624,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4336,Z7745,(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),Z5216,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z7009,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z686 16),(R Z4627 u103 103),Z7835,(R u16 Z686 16)⟩,⟨Z1755,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6180,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7170,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,Z7519,(R u65 Z29 65)⟩,⟨Z1120,(R (R Z4848 u63 63) u127 127),Z1120,Z1120⟩,⟨Z2040,(R Z5545 u100 100),Z2040,Z2040⟩,⟨Z2771,Z6520,Z2771,Z2771⟩⟩,⟨⟨Z290,Z4194,(R Z7622 u64 64),Z290⟩,⟨Z1352,Z5131,Z1352,Z1352⟩,⟨Z2211,(R (R Z5763 u100 100) u103 103),Z2211,Z2211⟩,⟨(R u60 Z2959 60),Z6668,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,(R Z4390 u103 103),(R Z7767 u64 64),Z495⟩,⟨(R u29 Z1507 29),Z5242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z6066,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3323,Z7060,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4671 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6252,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3593,Z7248,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7540,(R u65 Z68 65)⟩,⟨Z1186,(R (R (R Z4882 u63 63) u103 103) u127 127),Z1186,Z1186⟩,⟨Z2072,Z5577,Z2072,Z2072⟩,⟨Z2806,Z6560,Z2806,Z2806⟩⟩,⟨⟨Z323,Z4240,Z7702,Z323⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R u60 Z2245 60),(R Z5792 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3009 60),(R Z6711 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4463,Z7785,(R u76 Z539 76)⟩,⟨(R u29 Z1565 29),Z5280,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z6098 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3386,Z7119,Z3386,Z3386⟩⟩,⟨⟨Z906,Z4753,Z906,Z906⟩,⟨(R u109 Z1905 109),(R Z5410 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3652,Z7309,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,Z7559,(R u65 Z126 65)⟩,⟨(R u24 Z1217 24),Z5064,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2145,Z5633,Z2145,Z2145⟩,⟨Z2852,Z6595,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4284 u84 84) u103 103),Z7727,(R u16 Z355 16)⟩,⟨(R u60 Z1417 60),(R (R Z5189 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3068 60),Z6965,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R Z4568 u100 100),Z7808,(R u76 (R u68 Z600 68) 76)⟩,⟨Z1659,(R Z5313 u84 84),Z1659,Z1659⟩,⟨Z2478,Z6144,Z2478,Z2478⟩,⟨Z3471,Z7142,Z3471,Z3471⟩⟩,⟨⟨(R Z984 u84 84),Z4782,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1950,(R Z5467 u100 100),Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z6395,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,Z7362,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,Z7494,(R u1 Z15 1)⟩,⟨(R u93 Z1083 93),Z4821,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2001,(R (R Z5502 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2734,Z6444,Z2734,Z2734⟩⟩,⟨⟨Z270,(R Z4158 u103 103),Z7606,Z270⟩,⟨Z1328,(R (R Z5101 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2183,(R (R Z5692 u63 63) u127 127),Z2183,Z2183⟩,⟨Z2893,Z6632,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),Z4350,Z7749,(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z7014,Z3207,Z3207⟩⟩,⟨⟨(R Z720 u80 80),(R Z4643 u103 103),Z7840,(R Z720 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5350 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2516 113),Z6196,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7205,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,Z7525,(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R Z4862 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,Z5554,Z2044,Z2044⟩,⟨Z2776,Z6535,Z2776,Z2776⟩⟩,⟨⟨Z295,Z4202,(R Z7631 u64 64),Z295⟩,⟨Z1356,(R Z5148 u100 100),Z1356,Z1356⟩,⟨Z2224,(R Z5772 u100 100),Z2224,Z2224⟩,⟨Z2989,Z6680,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4418 u63 63) u127 127),Z7772,(R u76 Z499 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5250 u103 103),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2359 109),Z6074,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z7085,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z4692 u63 63) u127 127),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1823,(R Z5388 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2551 113),Z6258,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7258,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7544,Z88⟩,⟨(R Z1197 u88 88),(R (R Z4888 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5586 u63 63) u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R Z2835 u127 127),Z6570,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z331,(R (R Z4251 u63 63) u127 127),Z7710,Z331⟩,⟨Z1396,(R Z5168 u103 103),Z1396,Z1396⟩,⟨Z2253,(R (R Z5801 u63 63) u127 127),Z2253,Z2253⟩,⟨(R (R Z3047 u124 124) u127 127),Z6893,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4468 u63 63) u127 127),(R Z7793 u64 64),(R u76 Z544 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5286 u103 103),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,Z7126,Z3422,Z3422⟩⟩,⟨⟨(R Z931 u84 84),(R Z4758 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1924,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3658,Z7313,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4019 u103 103),Z7578,(R u65 Z130 65)⟩,⟨(R u24 Z1224 24),Z5071,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2156,Z5643,Z2156,Z2156⟩,⟨(R Z2861 u64 64),Z6604,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4306 u84 84),Z7733,(R u16 Z362 16)⟩,⟨(R u96 Z1440 96),(R Z5195 u84 84),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2306 45),Z5841,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6986,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4587 u63 63) u100 100) u127 127),Z7815,(R u76 Z607 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2486 u80 80),Z6152,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩,⟨⟨(R u24 Z990 24),(R Z4787 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1963,Z5474,Z1963,Z1963⟩,⟨(R u60 Z2645 60),Z6412,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3712,Z7367,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z4831,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2032,(R (R Z5520 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2749,Z6500,Z2749,Z2749⟩⟩,⟨⟨Z281,Z4176,Z7612,Z281⟩,⟨Z1333,(R Z5119 u103 103),Z1333,Z1333⟩,⟨Z2187,(R (R Z5701 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6644,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4362,Z7754,Z455⟩,⟨(R u93 Z1495 93),Z5228,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u96 Z3306 96),Z7022,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u16 Z729 16),Z4652,(R Z7845 u64 64),(R u16 Z729 16)⟩,⟨Z1787,(R Z5357 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z6204,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7209,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7532,(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2049,(R Z5561 u103 103),Z2049,Z2049⟩,⟨Z2782,Z6542,Z2782,Z2782⟩⟩,⟨⟨Z299,(R Z4216 u100 100),Z7690,Z299⟩,⟨Z1360,(R Z5153 u100 100),Z1360,Z1360⟩,⟨Z2237,(R Z5779 u100 100),Z2237,Z2237⟩,⟨(R Z2993 u124 124),Z6684,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z504,(R Z4438 u103 103),Z7776,Z504⟩,⟨(R u93 Z1531 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z6082,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3372,Z7089,Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4708 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R Z5397 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6266,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7272,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,Z7548,(R u1 Z102 1)⟩,⟨(R u24 Z1202 24),(R (R Z4897 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R Z5608 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6578,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z343,(R Z4258 u84 84),Z7716,Z343⟩,⟨Z1407,Z5176,Z1407,Z1407⟩,⟨(R Z2264 u12 12),(R (R Z5810 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3054 60),Z6924,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4511 u63 63) u127 127),Z7799,(R u76 Z548 76)⟩,⟨(R u96 Z1639 96),(R (R Z5297 u63 63) u127 127),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u16 Z2453 16),Z6130,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩,⟨⟨Z936,Z4770,Z936,Z936⟩,⟨Z1937,(R (R Z5430 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,Z7325,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,Z7583,(R u1 Z195 1)⟩,⟨Z1254,(R Z5076 u84 84),Z1254,Z1254⟩,⟨Z2160,(R (R Z5649 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2871,Z6612,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z369 24),Z4314,Z7737,(R u24 Z369 24)⟩,⟨(R u29 Z1471 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6994,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4592 u103 103),Z7821,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6158,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3500,Z7155,Z3500,Z3500⟩⟩,⟨⟨(R u24 Z996 24),(R Z4794 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1970,(R (R Z5480 u63 63) u127 127),Z1970,Z1970⟩,⟨Z2651,Z6420,Z2651,Z2651⟩,⟨Z3718,Z7375,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,Z7515,(R u65 Z25 65)⟩,⟨(R u24 Z1107 24),(R Z4839 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2036,(R (R Z5531 u63 63) u127 127),Z2036,Z2036⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z286,(R (R Z4187 u63 63) u127 127),(R Z7617 u64 64),Z286⟩,⟨Z1344,(R (R Z5126 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2198,(R Z5754 u100 100),Z2198,Z2198⟩,⟨Z2942,Z6658,Z2942,Z2942⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4367 u63 63) u127 127),(R Z7758 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5237 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z6058,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7032,Z3318,Z3318⟩⟩,⟨⟨(R Z773 u80 80),Z4660,Z7849,(R Z773 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5375 u84 84) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6214,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,Z7238,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,Z7536,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1155 24),(R (R Z4875 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2055,(R (R Z5571 u63 63) u127 127),Z2055,Z2055⟩,⟨Z2786,Z6550,Z2786,Z2786⟩⟩,⟨⟨Z310,(R Z4224 u103 103),Z7697,Z310⟩,⟨Z1370,Z5158,Z1370,Z1370⟩,⟨Z2241,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2241,Z2241⟩,⟨Z2997,Z6695,Z2997,Z2997⟩⟩,⟨⟨Z531,Z4450,Z7780,Z531⟩,⟨(R u93 Z1535 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6090,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,(R Z7094 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z883,(R (R Z4731 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1841 u4 4),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2574,Z6278,Z2574,Z2574⟩,⟨Z3645,(R Z7282 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3980,Z7554,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1208 24),(R Z5057 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2121 109),Z5620,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2844 24),Z6586,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4266 u84 84),Z7721,(R Z350 u103 103)⟩,⟨Z1411,Z5181,Z1411,Z1411⟩,⟨(R u76 Z2281 76),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3061 60),Z6951,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4557 u100 100) u103 103),Z7804,(R u76 (R u68 Z593 68) 76)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5306 u63 63) u127 127),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2469,Z6136,Z2469,Z2469⟩,⟨Z3462,Z7137,Z3462,Z3462⟩⟩,⟨⟨Z960,(R Z4776 u103 103),Z960,Z960⟩,⟨Z1946,(R (R Z5442 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6386,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3682,Z7353,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4048 u63 63) u127 127),Z7590,Z244⟩,⟨(R u93 Z1292 93),(R Z5083 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,(R Z5668 u100 100),Z2165,Z2165⟩,⟨Z2878,Z6616,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z386 68),Z4323,Z7741,(R u68 Z386 68)⟩,⟨(R u29 Z1483 29),(R Z5204 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u64 64),Z7002,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4615,Z7830,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,(R Z5331 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R Z6166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7161,Z3506,Z3506⟩⟩,⟨⟨Z1004,Z4804,Z1004,Z1004⟩,⟨Z1974,Z5490,Z1974,Z1974⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6428,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,⟨Z3726,Z7383,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7490,(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R (R Z4812 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,(R (R Z5498 u63 63) u127 127),Z1987,Z1987⟩,⟨(R u113 Z2713 113),Z6438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4132,Z7599,Z267⟩,⟨Z1321,(R Z5092 u100 100),Z1321,Z1321⟩,⟨Z2178,(R Z5681 u103 103),Z2178,Z2178⟩,⟨(R Z2890 u88 88),(R Z6626 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4338 u103 103),Z7746,(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),Z5217,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z7010,Z3195,Z3195⟩⟩,⟨⟨Z696,(R Z4631 u103 103),(R Z7836 u64 64),Z696⟩,⟨(R Z1759 u100 100),(R (R Z5342 u84 84) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2513 113),Z6182,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R Z7171 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,Z7522,(R u65 Z30 65)⟩,⟨Z1131,(R Z4859 u100 100),Z1131,Z1131⟩,⟨Z2041,(R Z5546 u100 100),Z2041,Z2041⟩,⟨Z2773,Z6524,Z2773,Z2773⟩⟩,⟨⟨Z291,Z4195,Z7625,Z291⟩,⟨Z1353,Z5133,Z1353,Z1353⟩,⟨Z2212,(R (R Z5764 u100 100) u103 103),Z2212,Z2212⟩,⟨(R u60 Z2962 60),Z6674,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4392 u103 103),Z7769,(R u76 Z496 76)⟩,⟨(R u29 Z1508 29),Z5243,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6068,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,(R Z7067 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4672 u63 63) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1819,(R Z5383 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6254,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,Z7250,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7541,(R u65 Z69 65)⟩,⟨Z1193,Z4884,Z1193,Z1193⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨Z2810,Z6564,Z2810,Z2810⟩⟩,⟨⟨Z325,Z4246,Z7705,Z325⟩,⟨Z1393,(R (R Z5164 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2247,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2247,Z2247⟩,⟨Z3041,Z6885,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z541 76),Z4464,(R Z7786 u64 64),(R u76 Z541 76)⟩,⟨(R u29 Z1567 29),Z5281,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R Z6100 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3412,Z7121,Z3412,Z3412⟩⟩,⟨⟨Z907,Z4754,Z907,Z907⟩,⟨(R u109 Z1906 109),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3653,Z7310,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4012 u100 100),(R Z7560 u64 64),(R u65 Z127 65)⟩,⟨(R u24 Z1220 24),Z5067,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2150,(R (R Z5637 u63 63) u127 127),Z2150,Z2150⟩,⟨(R u24 Z2853 24),Z6596,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4286 u84 84),Z7730,(R u24 Z356 24)⟩,⟨(R u60 Z1422 60),(R (R Z5192 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2301 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3072 60),Z6983,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4574 u100 100),Z7810,(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5317 u84 84) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2483 u80 80),Z6146,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3472,Z7143,Z3472,Z3472⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4783 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1954,(R Z5469 u100 100),Z1954,Z1954⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,Z7363,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7495,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z4825 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2003,(R (R Z5505 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2737,Z6494,Z2737,Z2737⟩⟩,⟨⟨Z275,(R Z4160 u103 103),Z7608,Z275⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨Z2184,Z5693,Z2184,Z2184⟩,⟨(R u49 Z2895 49),Z6634,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4351,Z7750,(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5225 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6032,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,Z7016,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u80 80),(R Z4644 u103 103),(R Z7841 u64 64),(R Z721 u80 80)⟩,⟨Z1763,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2517 113),Z6198,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3568,Z7206,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7528,(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R Z4863 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,(R (R Z5558 u63 63) u127 127),Z2045,Z2045⟩,⟨Z2777,Z6536,Z2777,Z2777⟩⟩,⟨⟨Z296,Z4203,(R Z7632 u64 64),Z296⟩,⟨Z1357,(R (R Z5149 u100 100) u103 103),Z1357,Z1357⟩,⟨Z2225,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2225,Z2225⟩,⟨Z2990,Z6681,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4419 u63 63) u127 127),Z7773,(R u76 Z500 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5252,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2360 109),Z6076,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩⟩,⟨⟨(R (R u16 (R Z802 u12 12) 16) u32 32),Z4702,(R (R u16 (R Z802 u12 12) 16) u32 32),(R (R u16 (R Z802 u12 12) 16) u32 32)⟩,⟨Z1824,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2552 113),Z6260,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R Z7545 u64 64),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),(R (R Z4893 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2080 u103 103),(R Z5590 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2836 u103 103),Z6572,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z332,(R (R Z4252 u63 63) u127 127),Z7712,Z332⟩,⟨Z1401,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1401,Z1401⟩,⟨(R u60 Z2254 60),(R (R Z5806 u63 63) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6894,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z545 76),Z4479,Z7794,(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6118,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3424,Z7128,Z3424,Z3424⟩⟩,⟨⟨(R Z932 u84 84),(R Z4760 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1925,(R Z5423 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3671,Z7314,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R Z4020 u103 103),Z7579,(R u76 (R u68 Z172 68) 76)⟩,⟨(R (R u24 Z1225 24) u32 32),(R (R Z5072 u63 63) u127 127),(R (R u24 Z1225 24) u32 32),(R (R u24 Z1225 24) u32 32)⟩,⟨Z2157,Z5645,Z2157,Z2157⟩,⟨Z2867,Z6606,Z2867,Z2867⟩⟩,⟨⟨(R u24 Z363 24),(R Z4308 u84 84),Z7734,(R u24 Z363 24)⟩,⟨(R u76 Z1442 76),(R Z5196 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2307 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6987,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R (R (R Z4588 u63 63) u100 100) u127 127),Z7818,(R u76 (R u68 Z611 68) 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5321 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2487 u80 80),Z6154,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3495,Z7150,Z3495,Z3495⟩⟩,⟨⟨Z991,(R (R Z4789 u84 84) u100 100),Z991,Z991⟩,⟨Z1966,Z5476,Z1966,Z1966⟩,⟨(R u60 Z2646 60),Z6414,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3713,Z7370,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7512,(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),Z4833,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2033,(R Z5524 u103 103),Z2033,Z2033⟩,⟨Z2750,Z6502,Z2750,Z2750⟩⟩,⟨⟨Z282,Z4182,Z7614,Z282⟩,⟨Z1335,Z5120,Z1335,Z1335⟩,⟨Z2188,(R (R Z5704 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,Z4363,Z7755,Z459⟩,⟨(R u93 Z1496 93),Z5229,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6048,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u96 Z3310 96),Z7024,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z750,Z4655,Z7846,Z750⟩,⟨Z1788,(R Z5359 u84 84),Z1788,Z1788⟩,⟨Z2522,Z6208,Z2522,Z2522⟩,⟨Z3574,Z7217,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7533,(R u1 Z45 1)⟩,⟨Z1148,Z4869,Z1148,Z1148⟩,⟨Z2050,(R Z5562 u103 103),Z2050,Z2050⟩,⟨Z2783,Z6544,Z2783,Z2783⟩⟩,⟨⟨Z300,Z4219,Z7691,Z300⟩,⟨Z1363,(R Z5155 u100 100),Z1363,Z1363⟩,⟨Z2238,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R Z6688 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z510,(R Z4439 u103 103),Z7777,Z510⟩,⟨(R u93 Z1532 93),(R Z5270 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6084,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4714,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R Z5398 u84 84),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z7276,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7549,(R u1 Z103 1)⟩,⟨(R u24 Z1204 24),Z4899,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2089 45),(R (R Z5609 u100 100) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2840,Z6580,Z2840,Z2840⟩⟩,⟨⟨Z347,(R Z4260 u84 84),(R Z7717 u64 64),Z347⟩,⟨Z1408,(R (R Z5177 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2269,(R (R Z5813 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u60 Z3055 60),Z6948,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z554,(R (R Z4512 u63 63) u127 127),Z7800,Z554⟩,⟨(R u96 Z1645 96),Z5299,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2456 u64 64),Z6131,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3456,Z7132,Z3456,Z3456⟩⟩,⟨⟨Z941,Z4771,Z941,Z941⟩,⟨Z1940,Z5434,Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,Z7330,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,Z7585,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z5078 u84 84) u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,(R (R Z5652 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2872,Z6613,Z2872,Z2872⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4316,Z7738,(R u24 (R u16 Z373 16) 24)⟩,⟨(R u29 Z1472 29),(R Z5201 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6995,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4595,(R Z7822 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6160,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,Z7156,Z3501,Z3501⟩⟩,⟨⟨Z998,(R (R (R Z4798 u63 63) u84 84) u127 127),Z998,Z998⟩,⟨Z1971,(R Z5484 u103 103),Z1971,Z1971⟩,⟨(R (R Z2675 u100 100) u124 124),Z6422,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3719,Z7377,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7516,(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),Z4840,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2037,(R Z5542 u100 100),Z2037,Z2037⟩,⟨Z2768,Z6512,Z2768,Z2768⟩⟩,⟨⟨Z287,(R (R Z4188 u63 63) u127 127),Z7618,Z287⟩,⟨Z1347,(R Z5128 u100 100),Z1347,Z1347⟩,⟨Z2199,(R Z5757 u100 100),Z2199,Z2199⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4368 u63 63) u127 127),Z7759,(R u76 Z486 76)⟩,⟨Z1500,(R Z5239 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6060,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z7034,Z3319,Z3319⟩⟩,⟨⟨(R Z774 u80 80),Z4666,(R Z7850 u64 64),(R Z774 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5376 u84 84) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3581,Z7239,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,Z7537,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1156 24),(R Z4876 u103 103),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2056,Z5572,Z2056,Z2056⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨Z320,Z4227,Z7698,Z320⟩,⟨Z1376,Z5159,Z1376,Z1376⟩,⟨Z2242,(R Z5789 u103 103),Z2242,Z2242⟩,⟨(R Z2998 u124 124),Z6696,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4451,Z7782,(R Z533 u12 12)⟩,⟨(R u93 Z1536 93),(R Z5277 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2384 45),Z6092,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,Z7099,Z3382,Z3382⟩⟩,⟨⟨Z894,(R (R Z4732 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1843 u4 4),(R Z5404 u84 84),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2575,Z6280,Z2575,Z2575⟩,⟨Z3647,Z7285,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3984,Z7555,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1211 24),Z5059,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2122 109),Z5623,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6588,Z2846,Z2846⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4274 u84 84) u100 100),(R Z7722 u64 64),(R Z351 u103 103)⟩,⟨Z1412,(R (R Z5182 u63 63) u127 127),Z1412,Z1412⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5823 u103 103),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u60 Z3062 60),Z6952,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4558 u100 100) u103 103),Z7805,(R u76 Z594 76)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5308,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨Z2472,Z6138,Z2472,Z2472⟩,⟨Z3463,Z7138,Z3463,Z3463⟩⟩,⟨⟨Z962,Z4778,Z962,Z962⟩,⟨Z1947,(R (R Z5453 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z6388,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3684,Z7355,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z247,Z4124,Z7591,Z247⟩,⟨(R u93 Z1293 93),(R Z5084 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R Z5670 u100 100),Z2170,Z2170⟩,⟨Z2880,Z6618,Z2880,Z2880⟩⟩,⟨⟨(R u68 Z392 68),(R Z4330 u100 100),Z7742,(R u68 Z392 68)⟩,⟨(R u93 Z1484 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z7003,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4616,(R Z7831 u64 64),Z671⟩,⟨Z1735,(R (R Z5332 u84 84) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2509 113),(R Z6167 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R Z7162 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4805 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1975,Z5492,Z1975,Z1975⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6430,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,⟨Z3729,Z7385,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7492,(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R Z4816 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,Z5499,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z268,Z4136,Z7600,Z268⟩,⟨Z1323,Z5093,Z1323,Z1323⟩,⟨Z2180,(R Z5682 u103 103),Z2180,Z2180⟩,⟨(R Z2891 u88 88),(R Z6628 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4340 u103 103),(R Z7747 u64 64),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),Z5218,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z5868 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,Z7011,Z3198,Z3198⟩⟩,⟨⟨(R Z718 u80 80),(R Z4635 u103 103),Z7837,(R Z718 u80 80)⟩,⟨(R Z1760 u100 100),(R Z5345 u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2514 113),Z6184,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z7174,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7523,(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4860 u100 100) u103 103),Z1140,Z1140⟩,⟨Z2042,(R Z5547 u100 100),Z2042,Z2042⟩,⟨Z2774,Z6528,Z2774,Z2774⟩⟩,⟨⟨Z293,Z4196,Z7628,Z293⟩,⟨Z1354,Z5136,Z1354,Z1354⟩,⟨Z2219,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2219,Z2219⟩,⟨Z2965,Z6676,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z497 76),Z4396,Z7770,(R u76 Z497 76)⟩,⟨(R u29 Z1509 29),Z5245,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z6070,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7082,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z792 16),Z4676,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1820,(R Z5385 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z6255,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7251,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7542,(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),Z4885,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5580 u63 63) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2820,(R Z6566 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z328,Z4247,Z7706,Z328⟩,⟨Z1394,(R Z5165 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2248 60),Z5798,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4466 u63 63) u127 127),Z7787,(R u76 Z542 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5283,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2409 109),Z6106,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,Z7122,Z3413,Z3413⟩⟩,⟨⟨Z926,Z4755,Z926,Z926⟩,⟨(R u109 Z1917 109),(R Z5413 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3654,Z7311,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,Z7564,(R u65 Z128 65)⟩,⟨(R (R u24 Z1222 24) u32 32),Z5068,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z2151,Z5638,Z2151,Z2151⟩,⟨(R u24 Z2856 24),(R Z6600 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z357,(R Z4290 u84 84),(R Z7731 u64 64),Z357⟩,⟨(R u60 Z1428 60),(R Z5193 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2302 45),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6984,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4576 u100 100),Z7812,(R u76 (R u68 Z605 68) 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5318 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),Z6148,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3488,Z7145,Z3488,Z3488⟩⟩,⟨⟨(R Z986 u84 84),(R Z4784 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1956,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1956,Z1956⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,⟨Z3708,Z7364,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7497,(R u65 Z19 65)⟩,⟨Z1091,(R Z4828 u100 100),Z1091,Z1091⟩,⟨Z2030,(R (R Z5508 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2742,Z6496,Z2742,Z2742⟩⟩,⟨⟨Z276,Z4164,Z7609,Z276⟩,⟨Z1330,(R (R Z5114 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2185,(R (R Z5697 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6636,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4352,Z7751,(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z5226,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6034,Z2329,Z2329⟩,⟨Z3209,Z7017,Z3209,Z3209⟩⟩,⟨⟨Z722,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7842 u64 64),Z722⟩,⟨Z1765,(R (R Z5353 u84 84) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7529,(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),(R Z4864 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2047,(R Z5559 u103 103),Z2047,Z2047⟩,⟨Z2780,Z6538,Z2780,Z2780⟩⟩,⟨⟨Z297,Z4204,Z7688,Z297⟩,⟨Z1358,(R Z5150 u100 100),Z1358,Z1358⟩,⟨Z2235,(R Z5774 u100 100),Z2235,Z2235⟩,⟨Z2991,Z6682,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4420 u63 63) u127 127),Z7774,(R u76 Z501 76)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5253,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2361 109),Z6078,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4703,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,(R (R Z5392 u84 84) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6262,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,Z7260,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,Z7546,(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),Z4894,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5593,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6574,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z334,(R Z4254 u84 84),Z7713,Z334⟩,⟨Z1404,Z5172,Z1404,Z1404⟩,⟨(R u60 Z2256 60),Z5807,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3049 u124 124),Z6895,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4487,(R Z7795 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1591 93),Z5294,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3427,Z7129,Z3427,Z3427⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4767 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1930,Z5425,Z1930,Z1930⟩,⟨(R u49 Z2590 49),Z6370,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3672,Z7317,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4023,Z7581,(R u76 (R u68 Z178 68) 76)⟩,⟨(R (R u24 Z1226 24) u32 32),(R Z5073 u84 84),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨Z2158,(R (R Z5646 u63 63) u127 127),Z2158,Z2158⟩,⟨Z2868,Z6608,Z2868,Z2868⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (R Z4310 u63 63) u84 84) u127 127),Z7735,(R u24 (R u16 Z367 16) 24)⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R Z5198 u84 84) u100 100),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2312 45),Z5845,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6992,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4590 u103 103),Z7819,(R (R u76 Z614 76) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6155,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,Z7152,Z3496,Z3496⟩⟩,⟨⟨Z993,(R (R Z4791 u84 84) u103 103),Z993,Z993⟩,⟨Z1967,Z5477,Z1967,Z1967⟩,⟨Z2647,Z6416,Z2647,Z2647⟩,⟨Z3715,Z7371,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7513,(R u65 Z23 65)⟩,⟨(R u24 Z1099 24),Z4836,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2034,Z5526,Z2034,Z2034⟩,⟨Z2754,Z6504,Z2754,Z2754⟩⟩,⟨⟨Z284,Z4184,Z7615,Z284⟩,⟨Z1341,Z5123,Z1341,Z1341⟩,⟨Z2189,(R (R Z5707 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4364,Z7756,Z478⟩,⟨(R u93 Z1497 93),Z5230,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6050,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7026 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4656,(R Z7847 u64 64),(R Z771 u80 80)⟩,⟨Z1789,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,Z7534,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1151 24),Z4872,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2052,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2052,Z2052⟩,⟨Z2784,Z6546,Z2784,Z2784⟩⟩,⟨⟨Z308,Z4220,Z7694,Z308⟩,⟨Z1368,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1368,Z1368⟩,⟨Z2239,(R Z5784 u100 100),Z2239,Z2239⟩,⟨(R Z2995 u124 124),Z6692,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,Z4442,Z7778,Z512⟩,⟨(R u93 Z1533 93),(R Z5271 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z6086,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3375,Z7092,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4719 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,(R Z5399 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,Z7550,(R u1 Z104 1)⟩,⟨(R u24 Z1205 24),(R (R Z4900 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2110 109),(R Z5612 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6582,Z2841,Z2841⟩⟩,⟨⟨(R Z348 u103 103),(R Z4262 u84 84),Z7718,(R Z348 u103 103)⟩,⟨Z1409,Z5178,Z1409,Z1409⟩,⟨(R u76 Z2272 76),(R (R Z5816 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3056 60),Z6949,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z555,(R Z4554 u100 100),Z7801,Z555⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5301,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨Z2466,Z6132,Z2466,Z2466⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩,⟨⟨Z957,Z4772,Z957,Z957⟩,⟨Z1943,Z5436,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3679,Z7344,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4045 u63 63) u127 127),Z7586,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z5079 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,(R Z5663 u100 100),Z2162,Z2162⟩,⟨Z2874,Z6614,Z2874,Z2874⟩⟩,⟨⟨(R u68 Z380 68),Z4318,Z7739,(R u68 Z380 68)⟩,⟨(R u29 Z1477 29),(R Z5202 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6996,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4603,Z7823,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,(R Z5328 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6162,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩,⟨⟨(R u24 Z1000 24),Z4799,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1972,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1972,Z1972⟩,⟨(R (R Z2676 u84 84) u124 124),Z6424,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3721,Z7380,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,Z7517,(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),(R Z4841 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2038,(R (R Z5543 u100 100) u103 103),Z2038,Z2038⟩,⟨Z2769,Z6514,Z2769,Z2769⟩⟩,⟨⟨Z288,(R Z4190 u84 84),Z7620,Z288⟩,⟨Z1348,Z5129,Z1348,Z1348⟩,⟨Z2209,(R (R (R Z5760 u63 63) u100 100) u127 127),Z2209,Z2209⟩,⟨(R u60 Z2947 60),Z6662,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4382 u100 100),Z7761,(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),Z5240,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6062,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7039,Z3320,Z3320⟩⟩,⟨⟨Z776,Z4667,(R Z7851 u64 64),Z776⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5377 u84 84) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7538 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),(R Z4879 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2070,Z5573,Z2070,Z2070⟩,⟨Z2797,Z6554,Z2797,Z2797⟩⟩,⟨⟨Z321,Z4228,Z7699,Z321⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨Z2243,(R Z5790 u103 103),Z2243,Z2243⟩,⟨Z2999,(R Z6700 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z534 u12 12),Z4454,Z7783,(R Z534 u12 12)⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6094,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,Z7100,Z3384,Z3384⟩⟩,⟨⟨Z904,Z4751,Z904,Z904⟩,⟨Z1871,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1871,Z1871⟩,⟨(R u49 Z2576 49),Z6284,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,Z7288,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3992,(R Z7556 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1213 24),Z5060,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2133,(R (R Z5624 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u24 Z2847 24),Z6592,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4276 u84 84) u100 100),Z7724,(R Z352 u103 103)⟩,⟨Z1413,(R (R Z5186 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R Z5824 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3066 60),Z6953,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4560 u100 100) u103 103),Z7806,(R u76 Z595 76)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z5309 u63 63) u127 127),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨Z2473,Z6140,Z2473,Z2473⟩,⟨Z3464,Z7139,Z3464,Z3464⟩⟩,⟨⟨Z979,Z4779,Z979,Z979⟩,⟨Z1948,(R Z5464 u100 100),Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6391,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,Z7356,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z261,(R Z4126 u84 84),Z7592,Z261⟩,⟨(R u93 Z1299 93),(R Z5086 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2171,Z2171⟩,⟨Z2883,Z6620,Z2883,Z2883⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4332 u100 100),Z7743,(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1485 93),Z5208,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z7004,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4619 u63 63) u127 127),(R Z7832 u64 64),(R u16 Z682 16)⟩,⟨Z1736,(R Z5334 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z6168 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩,⟨⟨Z1042,Z4806,Z1042,Z1042⟩,⟨Z1976,(R (R Z5493 u63 63) u127 127),Z1976,Z1976⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6432,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,⟨Z3733,Z7386,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7493,(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),(R Z4818 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1999,Z5501,Z1999,Z1999⟩,⟨Z2731,Z6442,Z2731,Z2731⟩⟩,⟨⟨Z269,Z4156,Z7605,Z269⟩,⟨Z1327,Z5098,Z1327,Z1327⟩,⟨Z2182,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2182,Z2182⟩,⟨(R Z2892 u88 88),Z6630,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4343,Z7748,(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5220,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R Z5871 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z7013,Z3206,Z3206⟩⟩,⟨⟨(R Z719 u80 80),(R Z4636 u103 103),(R Z7839 u64 64),(R Z719 u80 80)⟩,⟨(R Z1761 u100 100),(R Z5347 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2515 113),Z6194,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7204,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7524,Z35⟩,⟨(R Z1142 u88 88),(R Z4861 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2043,Z2043⟩,⟨Z2775,Z6534,Z2775,Z2775⟩⟩,⟨⟨Z294,Z4198,Z7630,Z294⟩,⟨Z1355,(R (R Z5137 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2223,(R Z5770 u100 100),Z2223,Z2223⟩,⟨Z2979,Z6678,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z498 76),Z4416,Z7771,(R u76 Z498 76)⟩,⟨(R u29 Z1510 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),Z6072,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3331,Z7084,Z3331,Z3331⟩⟩,⟨⟨(R (R u16 (R Z798 u12 12) 16) u32 32),(R (R Z4691 u63 63) u127 127),(R (R u16 (R Z798 u12 12) 16) u32 32),(R (R u16 (R Z798 u12 12) 16) u32 32)⟩,⟨Z1821,(R Z5386 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z7255,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7543,(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),Z4887,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5583 u63 63) u127 127),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6568 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4248,Z7708,Z329⟩,⟨Z1395,(R Z5166 u103 103),Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z5800,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6892,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4467 u63 63) u127 127),Z7789,(R u76 Z543 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5284 u63 63) u127 127),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2412 109),Z6108,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩,⟨⟨(R Z930 u84 84),Z4756,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1920 u103 103),(R (R (R Z5414 u63 63) u84 84) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z6364,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3656,Z7312,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨(R (R u24 Z1223 24) u32 32),Z5069,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z2152,(R (R Z5642 u63 63) u127 127),Z2152,Z2152⟩,⟨(R u24 Z2859 24),Z6602,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4298 u84 84),(R Z7732 u64 64),(R u24 (R u16 Z361 16) 24)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5194 u84 84),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u45 Z2303 45),Z5838,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6985,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4584 u100 100),Z7813,(R u76 (R u68 Z606 68) 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5319 u84 84) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),Z6150,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩,⟨⟨Z988,(R Z4785 u84 84),Z988,Z988⟩,⟨Z1962,(R Z5473 u103 103),Z1962,Z1962⟩,⟨Z2628,Z6410,Z2628,Z2628⟩,⟨Z3710,Z7365,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7498,(R u65 Z20 65)⟩,⟨Z1095,(R Z4830 u103 103),Z1095,Z1095⟩,⟨Z2031,Z5516,Z2031,Z2031⟩,⟨Z2748,Z6498,Z2748,Z2748⟩⟩,⟨⟨Z277,Z4175,Z7610,Z277⟩,⟨Z1332,(R Z5117 u100 100),Z1332,Z1332⟩,⟨Z2186,Z5700,Z2186,Z2186⟩,⟨(R u113 Z2927 113),Z6640,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,Z7752,(R u65 Z452 65)⟩,⟨(R u93 Z1494 93),(R Z5227 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u96 Z3305 96),Z7020,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z724,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7844,Z724⟩,⟨Z1770,(R (R Z5355 u84 84) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6202,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,Z7208,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7531,(R u1 Z43 1)⟩,⟨Z1146,(R Z4866 u100 100),Z1146,Z1146⟩,⟨Z2048,(R Z5560 u103 103),Z2048,Z2048⟩,⟨Z2781,Z6540,Z2781,Z2781⟩⟩,⟨⟨Z298,(R Z4215 u100 100),Z7689,Z298⟩,⟨Z1359,(R Z5151 u100 100),Z1359,Z1359⟩,⟨Z2236,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2236,Z2236⟩,⟨Z2992,Z6683,Z2992,Z2992⟩⟩,⟨⟨Z502,Z4435,(R Z7775 u64 64),Z502⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5257 u63 63) u127 127),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2362 109),Z6080,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4707 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6264,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3637,Z7266,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7547,(R u1 Z101 1)⟩,⟨Z1200,Z4896,Z1200,Z1200⟩,⟨Z2083,(R (R Z5597 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2838 u103 103) u127 127),Z6576,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z340,(R Z4256 u84 84),Z7715,Z340⟩,⟨Z1406,Z5174,Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z5809,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6918,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),Z4507,Z7797,(R u76 Z547 76)⟩,⟨(R u93 Z1593 93),Z5296,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2442 16),Z6128,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3452,Z7130,Z3452,Z3452⟩⟩,⟨⟨Z934,(R Z4768 u84 84),Z934,Z934⟩,⟨Z1936,Z5427,Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6376,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3674,Z7318,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z4031,Z7582,(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨(R (R u24 Z1227 24) u32 32),(R Z5074 u84 84),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨Z2159,Z5648,Z2159,Z2159⟩,⟨Z2869,Z6610,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4312 u63 63) u84 84) u127 127),Z7736,(R u16 Z368 16)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5199 u84 84),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u109 Z2313 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6993,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4591 u103 103),Z7820,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5323 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),Z6156,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3498,Z7154,Z3498,Z3498⟩⟩,⟨⟨(R u24 Z994 24),(R Z4792 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1969,Z5479,Z1969,Z1969⟩,⟨(R u60 Z2648 60),Z6418,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3716,Z7374,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z7514,(R u65 Z24 65)⟩,⟨Z1101,(R (R Z4837 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2035,Z5527,Z2035,Z2035⟩,⟨Z2757,Z6508,Z2757,Z2757⟩⟩,⟨⟨Z285,(R (R Z4185 u63 63) u127 127),Z7616,Z285⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨Z2197,(R (R Z5753 u100 100) u103 103),Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4366 u63 63) u127 127),Z7757,(R Z481 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z6052,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩,⟨⟨(R Z772 u80 80),Z4659,(R Z7848 u64 64),(R Z772 u80 80)⟩,⟨Z1791,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z7221,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,Z7535,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1154 24),Z4874,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2053,Z5567,Z2053,Z2053⟩,⟨Z2785,Z6548,Z2785,Z2785⟩⟩,⟨⟨Z309,(R Z4222 u103 103),Z7695,Z309⟩,⟨Z1369,(R Z5157 u103 103),Z1369,Z1369⟩,⟨Z2240,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2240,Z2240⟩,⟨(R Z2996 u124 124),Z6694,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z529,Z4444,Z7779,Z529⟩,⟨(R u93 Z1534 93),(R Z5272 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6088,Z2382,Z2382⟩,⟨Z3376,Z7093,Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4720 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1839,(R Z5401 u84 84),Z1839,Z1839⟩,⟨(R u113 Z2558 113),Z6274,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,Z7281,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3946,Z7552,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1207 24),(R (R Z4903 u63 63) u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨(R Z349 u103 103),(R Z4264 u84 84),Z7720,(R Z349 u103 103)⟩,⟨Z1410,Z5179,Z1410,Z1410⟩,⟨(R u76 Z2275 76),(R Z5819 u103 103),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3060 60),Z6950,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z564,(R Z4556 u100 100),Z7803,Z564⟩,⟨(R u96 (R Z1654 u88 88) 96),(R (R Z5302 u63 63) u127 127),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨Z2467,Z6134,Z2467,Z2467⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩,⟨⟨Z959,(R Z4774 u100 100),Z959,Z959⟩,⟨Z1945,Z5438,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3680,Z7347,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4047 u63 63) u127 127),Z7588,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z5081 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,(R Z5667 u100 100),Z2164,Z2164⟩,⟨Z2877,Z6615,Z2877,Z2877⟩⟩,⟨⟨Z383,Z4319,(R Z7740 u64 64),Z383⟩,⟨(R u29 Z1479 29),(R Z5203 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2317 109),Z5853,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z7001,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4608,Z7825,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1729,(R (R Z5330 u84 84) u100 100),Z1729,Z1729⟩,⟨(R u113 Z2507 113),Z6164,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7160,Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4803 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1973,Z5489,Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u100 100),Z6426,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3722,Z7381,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,Z7518,(R u65 Z28 65)⟩,⟨Z1114,Z4844,Z1114,Z1114⟩,⟨Z2039,(R Z5544 u100 100),Z2039,Z2039⟩,⟨Z2770,Z6516,Z2770,Z2770⟩⟩,⟨⟨Z289,(R Z4192 u84 84),Z7621,Z289⟩,⟨Z1349,(R Z5130 u103 103),Z1349,Z1349⟩,⟨Z2210,(R (R Z5762 u100 100) u103 103),Z2210,Z2210⟩,⟨(R u60 Z2958 60),Z6664,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4388,(R Z7765 u64 64),(R u76 Z489 76)⟩,⟨(R u29 Z1506 29),Z5241,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),Z6064,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,Z7054,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z779 16),Z4668,(R Z7852 u64 64),(R u16 Z779 16)⟩,⟨(R Z1815 u100 100),(R (R Z5378 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6244,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,Z7242,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7539,(R u65 Z67 65)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨Z2071,(R (R Z5576 u63 63) u127 127),Z2071,Z2071⟩,⟨Z2803,Z6556,Z2803,Z2803⟩⟩,⟨⟨Z322,Z4235,Z7700,Z322⟩,⟨Z1382,Z5161,Z1382,Z1382⟩,⟨Z2244,(R Z5791 u103 103),Z2244,Z2244⟩,⟨(R u60 Z3002 60),Z6704,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4462,Z7784,(R Z536 u12 12)⟩,⟨(R u29 Z1564 29),Z5279,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6096,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3385,(R Z7106 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z905,(R Z4752 u84 84),Z905,Z905⟩,⟨(R u45 Z1873 45),(R Z5408 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2577 49),Z6286,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3651,Z7307,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,Z7558,(R u65 Z125 65)⟩,⟨(R u24 Z1214 24),(R Z5063 u100 100),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2136,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2136,Z2136⟩,⟨(R u24 Z2850 24),Z6594,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z353,(R Z4280 u84 84),Z7725,Z353⟩,⟨Z1415,Z5188,Z1415,Z1415⟩,⟨(R u45 Z2298 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3067 60),Z6956,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4564 u100 100),(R Z7807 u64 64),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z5312 u63 63) u127 127),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨Z2475,Z6142,Z2475,Z2475⟩,⟨Z3469,Z7140,Z3469,Z3469⟩⟩,⟨⟨(R Z983 u84 84),Z4780,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1949,(R Z5466 u100 100),Z1949,Z1949⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,Z7357,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z262,(R Z4128 u84 84),Z7594,Z262⟩,⟨Z1304,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1304,Z1304⟩,⟨Z2176,Z5673,Z2176,Z2176⟩,⟨Z2887,Z6622,Z2887,Z2887⟩⟩,⟨⟨Z406,Z4334,Z7744,Z406⟩,⟨(R u93 Z1486 93),Z5213,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z7007,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4620 u63 63) u127 127),Z7833,(R u16 Z685 16)⟩,⟨Z1737,(R Z5336 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6178,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,Z7168,Z3546,Z3546⟩⟩,⟨⟨(R u29 Z1044 29),Z4809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,Z5494,Z1983,Z1983⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,(R Z7387 u64 64),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32092 ok32092)
