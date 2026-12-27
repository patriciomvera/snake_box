import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 8781587017975575740452) (lf 57349)) (node (lf 3020201997) (lf 7084360455804573614104) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1071984265065775208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109961364422788) (lf 864780749122306076) (lf 9076734934150581715000) (lf 109961364422788)) (node (lf 134702322573477) (lf 7896161312436369653788) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 1062934733606715404) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390102) (lf 8560027918612425900046) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339658901) (lf 112163272884264) (lf 9076897092324469669996) (lf 99516339658901)) (node (lf 499763) (lf 116561655005256) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 936833944711200790) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002305) (lf 8781695095570539806740) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 846763051944411276) (lf 1135019269370642508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 1135019264605519912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349)) (node (lf 3211577) (lf 140749836845088) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3506557) (lf 8707691956389057855526) (lf 1597575)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9371909859828724056118) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 1108016360619688046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 1144021518205829148) (lf 9002902928456405270596) (lf 13758472331)) (node (lf 65424767508503) (lf 16912449576) (lf 65424767508503) (lf 65424767508503)) (node (lf 7986667543) (lf 1130511268139532302) (lf 7986667543) (lf 7986667543)) (node (lf 17249001717) (lf 8560226076996030562318) (lf 17249001717) (lf 17249001717))) (node (node (lf 10256632912558071889926) (lf 918828892922937388) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 107756703186971) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 8264961094718503436332) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 1062963868517138464) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1351813) (lf 83567380332568) (lf 1153030367398641702) (lf 1351813)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423588385046542) (lf 9298122889031309770816) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 893009) (lf 7305658327697637818380) (lf 893009) (lf 893009))) (node (node (lf 11745222791) (lf 12885450816) (lf 1153055658179723332) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 109962840309806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839069209) (lf 137998641659924) (lf 5839069209) (lf 5839069209)) (node (lf 2056315) (lf 1062930883167911956) (lf 2056315) (lf 2056315))) (node (node (lf 963870386017198214) (lf 819754099167117364) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107741) (lf 918829986595848232) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 135248185573408) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211543) (lf 8707800033984021921814) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682161262724) (lf 100065759117336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839052807) (lf 8265105209906579554348) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 1130534361507938372) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 140753998102560) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 954870333587488792) (lf 8560172056890246201400) (lf 1237127)) (node (lf 12148170899) (lf 7084333436405832597532) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 698139315498287116) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 8707529813608332689422) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 1153055658313941062) (lf 7748434236364146507923)) (node (lf 94298575369917379513745432) (lf 105565330604086) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056413) (lf 1071941933398343700) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 7305739396888977145876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393365) (lf 1135012667535679552) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1008906378532012072) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 140748494503968) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 954846689523728408) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416069) (lf 7896161322331974303790) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 1107994370387132486) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 9076626836764408348708) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 8707908128071660404772) (lf 155655)) (node (lf 130303739125925) (lf 9297969744653746339864) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 1130538761970434152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 8781713129760258621496) (lf 11476787339)) (node (lf 134702591025317) (lf 9298122869240100470812) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130537656284774412) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 7674593210272011567118) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136316053) (lf 117660831105064) (lf 117110136316053) (lf 117110136316053)) (node (lf 516123) (lf 139651399532616) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 1062934734277804054) (lf 8389369933) (lf 8389369933)) (node (lf 17249050849) (lf 9076861015148939018260) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414155484147122316) (lf 963886881576763476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441906360) (lf 1144030862041055272) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1130534359494672422) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 1062957271447273504) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1153022670817132582) (lf 1335443)) (node (lf 4228243471) (lf 9298167903037351002136) (lf 4228243471) (lf 4228243471)) (node (lf 8707854109071898132676) (lf 7896107289032050409536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877742) (lf 140754334679156) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 11544059948) (lf 8781587035567761784900) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1130517865209397262) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 8781713106670514438158) (lf 17249001657) (lf 17249001657))) (node (node (lf 10256777044238889312262) (lf 1008900885470511148) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 2056363) (lf 783720896249823272) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 108862053597216) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 7674674279463350894614) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 7084252369413516525592) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130537659237564472) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 1062977062656868384) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 9076734924254977064998) (lf 13221601413)) (node (lf 4362461229) (lf 810733698323644444) (lf 4362461229) (lf 4362461229)) (node (lf 5436448841) (lf 9298113886230101524552) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1153022669072302092) (lf 16577896691) (lf 16577896691))) (node (node (lf 1712271) (lf 13690830915) (lf 9002947965552190685254) (lf 1712271)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510157849) (lf 1130494775867523092) (lf 6510157849) (lf 6510157849)) (node (lf 2089211) (lf 140747420729364) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 1135006073083625524) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 1144009971319816232) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 17181925408) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 9076843001849941131286) (lf 3391773) (lf 3391773))) (node (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 7379562416274619760686) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 140750642962500) (lf 16577781959) (lf 16577781959)) (node (lf 3211609) (lf 7674593222366639472676) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 1143997876692082712) (lf 1153029269094957112) (lf 11208351879)) (node (lf 16308920467) (lf 8264952078723155656732) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 738675560435449868) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 747675606019473422) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190542357) (lf 17047249022) (lf 8781713142954398154832) (lf 46731190542357)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 140754333892628) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 9076626827968315326484) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 963875879145439272) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1062940778772611104) (lf 3211559) (lf 3211559))) (node (node (lf 3825541157) (lf 6420241640352802766872) (lf 3825541157) (lf 3825541157)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 8560172045895129923620) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 9003074047650059616292) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 7379562420672666271798) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 1099008061853302892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42333143932939) (lf 954848888547205148) (lf 9076870042139403075640) (lf 42333143932939)) (node (lf 9002857885867424759972) (lf 12080021544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 137998239006734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 8707691943194918322190) (lf 17114783959) (lf 17114783959))) (node (node (lf 6641530511650192507012) (lf 783720904101576748) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 138552156323916) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130538756467507222) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124213952) (lf 1062931982679539734) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 53330676293657) (lf 1144030862041055299) (lf 53330676293657) (lf 53330676293657)) (node (lf 614467) (lf 1144037459110920232) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 140750642249760) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 8781532975879558823974) (lf 1409392645)) (node (lf 131403384971431) (lf 98966515908636) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 7896125303430559924288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 891789696731185164) (lf 7449976937) (lf 7449976937))) (node (node (lf 13758734477) (lf 11677491246) (lf 8781695121958818873412) (lf 13758734477)) (node (lf 135802505339063) (lf 116559775957036) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108003719927611542) (lf 1071941932995690510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443580601) (lf 7674521155976508391444) (lf 16443580601) (lf 16443580601))) (node (node (lf 100615582834823) (lf 1144008874291871788) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 918828887084204072) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 138004279394336) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 9076626829067826954262) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 7895909108658213191704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 140753058463776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 864774695835664408) (lf 9076861025044543668262) (lf 1105927)) (node (lf 532527) (lf 954848888546983964) (lf 532527) (lf 532527)) (node (lf 663625) (lf 7896161338824648720460) (lf 663625) (lf 663625)) (node (lf 2007157) (lf 8781532961585907662860) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 14228676692) (lf 9003056051943247773766) (lf 1543675923)) (node (lf 31339772813337) (lf 105565196386356) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145536024) (lf 891797948303196180) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 14020088513050675347548) (lf 7674584206371291693076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410071) (lf 918839888039215168) (lf 3825410071) (lf 3825410071)) (node (lf 12684992669) (lf 918833285130780712) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 882795697320525860) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 1153055655092715542) (lf 3522845) (lf 3522845))) (node (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 8265006131814288850990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 9002758795676143108132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 8781541992974418231352) (lf 13356032135)) (node (lf 64325255864357) (lf 7822284264148849655836) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 1062927584633028622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840614172431630340) (lf 107214061027368) (lf 1153052360450097232) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 109964048269376) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1130493676490096662) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 8560172037099036901396) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33537319477261) (lf 1144024264971190339) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114325167) (lf 918844280247222312) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130504672680280102) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 882806686598234144) (lf 3326247) (lf 3326247))) (node (node (lf 11745468587) (lf 7527046284777389129752) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 7527136372163099492404) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1071971070926241872) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 7674737337554715590692) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1153055656032239652) (lf 1335429)) (node (lf 1062944631225090188) (lf 7896107267041817853976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 8265006136212335362102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 1108015258960576620) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270128132100) (lf 1134996726765027356) (lf 7674737355146901635140) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 13690830888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 1130494775464869902) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 8707745986390446866446) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 864785697394393132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 91269867290656) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 7674584207470803320854) (lf 3285391) (lf 3285391))) (node (node (lf 10625756967207516209176) (lf 1144031966183538774) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 936849887965347896) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 1071965570347876384) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 8707755006783841157158) (lf 4630683653)) (node (lf 131404458745999) (lf 112160655638556) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436399631) (lf 8265096213702441074752) (lf 5436399631) (lf 5436399631)) (node (lf 909417) (lf 7305649320498383061004) (lf 909417) (lf 909417))) (node (node (lf 7527046286980775231620) (lf 13087703092) (lf 9076861041537218084932) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167561) (lf 140754333843470) (lf 5839167561) (lf 5839167561)) (node (lf 140753999134904) (lf 882786895388737556) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 819738705199775878) (lf 918829992434565166) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074909) (lf 1144008871808172072) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 138004682096672) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 8560172038198548529174) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 10200875032) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1130531062973005892) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 1108016358136594464) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617434119) (lf 918817891968114712) (lf 9076897053841562697766) (lf 2617434119)) (node (lf 532521) (lf 7379472334386467536924) (lf 532521) (lf 532521)) (node (lf 6510223433) (lf 9371909876321398472788) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 1153049057351761932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 15033720928) (lf 9076861042636729712710) (lf 12013707411)) (node (lf 35737953542185) (lf 117659824472116) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608356753915930) (lf 1044920335634071572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 6789149498030877360148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825475609) (lf 954868679756505152) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 900819985864507432) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 936838892849070116) (lf 843843) (lf 843843)) (node (lf 3277089) (lf 936838887815544864) (lf 3277089) (lf 3277089))) (node (node (lf 1035927981061849222) (lf 819738698689347608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 7896107279136445759534) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 1130533262130511942) (lf 15638241481) (lf 15638241481)) (node (lf 3539291) (lf 7305739405685070168100) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 878296495806578716) (lf 8560226100085774745656) (lf 1253509)) (node (lf 93091568025198314593337364) (lf 7896107269240841109532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1130512367516958732) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 107215269134376) (lf 1153051262549065832) (lf 99516339626131)) (node (lf 12416622745) (lf 123158187999296) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 882790749182656534) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 8707754996888236507156) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127663781805736280084) (lf 963882483530252364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1135017065582231592) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819)) (node (lf 3506485) (lf 1062950674377408544) (lf 3506485) (lf 3506485))) (node (node (lf 15772016811) (lf 7084333434206809341976) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 9298023803242437673012) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 1130538760359821392) (lf 139104127639757) (lf 139104127639757)) (node (lf 3285391) (lf 9076689887159191650340) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 9002947946860493013028) (lf 155653)) (node (lf 7315234853) (lf 7379508360984463310872) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 7896125296833490157620) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1130534363923857512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 864776894858919964) (lf 1153035866164822072) (lf 1006739467)) (node (lf 103916265447589) (lf 8265096193911231774748) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 8781388847497343172622) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117108525703317) (lf 116553870016547) (lf 1153055660864077932) (lf 117108525703317)) (node (lf 499739) (lf 117661166649416) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 9076843000750429503508) (lf 17249067233) (lf 17249067233))) (node (node (lf 990878240020267148) (lf 1144026463994478659) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 1144026463994478632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1062940781927301158) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 891820483057057824) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3539325) (lf 8781478932684030279718) (lf 1204363)) (node (lf 3154468879) (lf 7896161310237346398232) (lf 3154468879) (lf 3154468879)) (node (lf 114912724033677) (lf 9371954895824997842998) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 1130538762373087342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 1335336) (lf 1153030369411907652) (lf 95118293049483)) (node (lf 30239992635415) (lf 17046683688) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 891797947900542990) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896681) (lf 8781587005880947834894) (lf 16577896681) (lf 16577896681))) (node (node (lf 10256777027746147745798) (lf 918841537910636588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466523) (lf 138553498501216) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 107762541953056) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 8707610882799672016918) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 702645107438092312) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 7379562415175108132908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 1071971067906097184) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 107212584583192) (lf 8560226090190170095654) (lf 1613957)) (node (lf 1071961176664227982) (lf 139648446742556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879407054862) (lf 9371954901322555981888) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 860241) (lf 7305739392490930634764) (lf 860241) (lf 860241))) (node (node (lf 95667109314694) (lf 13087801408) (lf 8560226107782356140102) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 112161863598126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256201) (lf 738675560972320788) (lf 6510256201) (lf 6510256201)) (node (lf 1024123) (lf 1071938082556870676) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 963865983540641832) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 138005219033120) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277079) (lf 9076734915458884042774) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298167914032467279916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1098986071620747332) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 6789149506826970382372) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 963853888912908312) (lf 8707746009480191049784) (lf 1368199)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 1130484879725854732) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 6051207674188580175886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 16913031292) (lf 8707908152260916215888) (lf 1220629)) (node (lf 11511025036863824265240) (lf 109963377180726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810587) (lf 1130534358286712852) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 7674674278363839266836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640532) (lf 1144019869408149568) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341879) (lf 900825483422728232) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1130533259848810532) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 828753594659684384) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 963853888912687128) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 9371909855430677545006) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 1153022670682914852) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548871) (lf 3277175) (lf 8781695104366632828964) (lf 548871)) (node (lf 130303739125901) (lf 8264961083723387158552) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 9298113875234985246772) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 140754334580840) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624500363) (lf 918820090991370268) (lf 9076861034940148318264) (lf 13624500363)) (node (lf 134702591025301) (lf 9371909845535072895004) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 140747891376140) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 8707610878401625505806) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 123156241842216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 116561923440716) (lf 1007679) (lf 1007679)) (node (lf 6241755165) (lf 1130533258909286422) (lf 6241755165) (lf 6241755165)) (node (lf 17249050817) (lf 828744798566613014) (lf 17249050817) (lf 17249050817))) (node (node (lf 35736342732825) (lf 1008922877850550356) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 1008923970718318632) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130537658029604902) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 1071964470836232224) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7305793449980110340134) (lf 1597587)) (node (lf 7449468943) (lf 10469310492) (lf 7449468943) (lf 7449468943)) (node (lf 8117504253868195217548) (lf 8265042170506912530496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663150) (lf 140754334695542) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13758472325) (lf 11543273516) (lf 9002947964452679057476) (lf 13758472325)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 1044920335231418382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577798329) (lf 9076861011850404134926) (lf 16577798329) (lf 16577798329))) (node (node (lf 10256777044238822162438) (lf 1008913530458210348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 810742494416699432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 138001997414432) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 8560117995003019984918) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 7379400274593406222360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 8265006130714777223212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1130538758749208632) (lf 7986815079) (lf 7986815079)) (node (lf 3260743) (lf 1071984262045827104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 783709902542848024) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 385069) (lf 864776894657396764) (lf 385069) (lf 385069)) (node (lf 6510223437) (lf 8265105225299742343240) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 7305793435686459179020) (lf 16443662515) (lf 16443662515))) (node (node (lf 1712269) (lf 13691805772) (lf 9076734941847163109446) (lf 1712269)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634376) (lf 1130504671472320532) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2056435) (lf 6125057704176870785044) (lf 2056435) (lf 2056435))) (node (node (lf 1677910037) (lf 864791194952532022) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 819754091852234792) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 747687708499165220) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440925) (lf 9076861016248450646038) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120682653817520134) (lf 117657945423896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 7527136368864564609070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 140750642700356) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 8560036937906308562980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355835527) (lf 1144021517937393688) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 7896026204447548293148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 882783596853854222) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801155093) (lf 94568939094056) (lf 9003074071839315427408) (lf 46732801155093)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 85222217744406) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 1153022669609173012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 1008911876090232872) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1130538757407031332) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1071947978161569824) (lf 3227943) (lf 3227943))) (node (node (lf 7046766629) (lf 6641602569237720039448) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 7896026217641687826484) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613)) (node (lf 3309923) (lf 8707745998485074772004) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9076861023945032040484) (lf 1106053)) (node (lf 130304812884109) (lf 7896071238244798824472) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 954870333855924252) (lf 1153052358839484472) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 12214255656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 9002839848374808018958) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822122132367603810436) (lf 878297596391964716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 139651667968076) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 140754333909014) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 1071939182068498454) (lf 3162371) (lf 3162371))) (node (node (lf 1297071879269613592) (lf 1144030866671910996) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 680003) (lf 9297942734051098345516) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130511270958104632) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 936857579513495584) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 107212852977692) (lf 1153029267886997542) (lf 2483134469)) (node (lf 105015105872015) (lf 100066027552796) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 1062926485121400844) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049477) (lf 13087653934) (lf 9076843027138708570180) (lf 95118293049477)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 1130534357884059662) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248886969) (lf 738671705165398036) (lf 17248886969) (lf 17248886969))) (node (node (lf 118207768879239) (lf 1144021519279570988) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 954857684640038952) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 129752774836256) (lf 17114603743) (lf 17114603743)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044026257412) (lf 8264843990133075312664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 1071986461069115424) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 878307490654584856) (lf 1153051258119880742) (lf 1543626759)) (node (lf 4362444841) (lf 963856087935942684) (lf 4362444841) (lf 4362444841)) (node (lf 794705) (lf 8265096220299510841420) (lf 794705) (lf 794705)) (node (lf 68727329415221) (lf 8560181039900245147660) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422740499) (lf 14362632278) (lf 9076843028238220197958) (lf 3422740499)) (node (lf 35737953558569) (lf 109963242962996) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054011318296) (lf 1130512368053829652) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 14020088513050675216444) (lf 8707601874500905631764) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338296188949) (lf 918839882200670272) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091053) (lf 954862082686615592) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1130511269615927332) (lf 827459) (lf 827459)) (node (lf 3178785) (lf 747687700647411744) (lf 3178785) (lf 3178785))) (node (node (lf 819750800901554310) (lf 774702701744554008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9371810776238875213870) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 1044943975603830854) (lf 7047028777) (lf 7047028777)) (node (lf 3391835) (lf 9076545771971115532324) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 89620666974236) (lf 9002902921859335503928) (lf 1253511)) (node (lf 64325255864341) (lf 7896071240443822080028) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 882790748511567884) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1071934784021987342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86321931657363) (lf 98966985670696) (lf 1153055658985029712) (lf 86321931657363)) (node (lf 12416639129) (lf 112163071557696) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 747682760361295894) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 8781532965983954173972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129505521677) (lf 1144024269602144328) (lf 51129505521677) (lf 51129505521677)) (node (lf 1144019871287656622) (lf 954873077803057192) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 891813885987192864) (lf 3244337) (lf 3244337))) (node (node (lf 11611234443) (lf 7822194189957278826520) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 7822284277342989189172) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389500973) (lf 1130534362313244752) (lf 8389500973) (lf 8389500973)) (node (lf 3260777) (lf 8560181053094384680996) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7305739406784581795878) (lf 1597573)) (node (lf 1062952877763674252) (lf 7822338305145354944536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 7896107283534492270646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909359) (lf 1130538762238869612) (lf 909359) (lf 909359))) (node (node (lf 9887797121271134789636) (lf 1134992876326379548) (lf 8560181070686570725444) (lf 9887797121271134789636)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 6376054855) (lf 828747553117241358) (lf 6376054855) (lf 6376054855)) (node (lf 140204310323415) (lf 8781532962685419290638) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230220957885309060) (lf 864785690951942188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564843) (lf 139652204838996) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 137999849668640) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 8560027923010472411158) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 1107994367903711264) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 8781541983078813581350) (lf 4630814725)) (node (lf 855780147877691534) (lf 116558702215196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449747471) (lf 9298113881832055013440) (lf 7449747471) (lf 7449747471)) (node (lf 909393) (lf 7674584201973245181964) (lf 909393) (lf 909393))) (node (node (lf 1171471) (lf 12215148598) (lf 1153051260133146692) (lf 1171471)) (node (lf 135802505322647) (lf 98967723868206) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167513) (lf 698140415546802196) (lf 5839167513) (lf 5839167513)) (node (lf 135256306679992) (lf 891794094777696276) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 963853893275631750) (lf 954858784151855150) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 819750793317302312) (lf 8389107765) (lf 8389107765)) (node (lf 6510338081) (lf 138005084799008) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 810742502000967812) (lf 94568200896536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 8265060173910305767468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1062957274601717828) (lf 16040927463) (lf 16040927463)) (node (lf 3539277) (lf 140753461166112) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764917767) (lf 918841536568459288) (lf 1153055656166457382) (lf 4764917767)) (node (lf 1369129474180087848) (lf 7527046286976412385308) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 123709085556937) (lf 137998775836694) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101521842143284) (lf 8781713105571002810380) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14161191059) (lf 15033172035) (lf 1153051260267364422) (lf 14161191059)) (node (lf 35737953542169) (lf 123157382692916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 8707610881700160389140) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893333) (lf 963875879145463872) (lf 10268893333) (lf 10268893333)) (node (lf 4362592311) (lf 918834384642424872) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 1130517866685792292) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 1044925280483049504) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707295297670) (lf 864774695634141208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 9371846805035894243374) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 1071965573368102982) (lf 128108541542600) (lf 128108541542600)) (node (lf 3318163) (lf 7674674287159932289060) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 783715955829489692) (lf 8707800052675719594040) (lf 1646725)) (node (lf 93091568025198314593222676) (lf 9371846795140289593372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852433429) (lf 936833944040112140) (lf 7852433429) (lf 7852433429)) (node (lf 69826975260727) (lf 7231862345302922264590) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108525670547) (lf 109962102112296) (lf 1153052362060709992) (lf 117108525670547)) (node (lf 12953526425) (lf 138551351017536) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 8560226080294565445652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85837127663781805736280076) (lf 1008918477656555596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744825) (lf 1144024264971190312) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 936839992360697894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 1071957873766367264) (lf 3359031) (lf 3359031))) (node (node (lf 15771984011) (lf 7527055291976643887128) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 7527172400960118521908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 140754334384208) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457393) (lf 1153030367264423972) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3342709) (lf 9076734923155465437220) (lf 548869)) (node (lf 7315234829) (lf 7527082313574408159256) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 8265060178308352278580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1099005862830047336) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 878307490923020316) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 103916265447573) (lf 9298113862040845713436) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 1130534357749841932) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 9076536752677232869390) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190661) (lf 116553870237736) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007677) (lf 123158724870216) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941)) (node (lf 17249067201) (lf 1153049057888632852) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282651873428) (lf 1144026468625399884) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 963886874261880872) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149)) (node (lf 3309881) (lf 936856480001851424) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3359103) (lf 9002839861568947552294) (lf 1335435)) (node (lf 3154436111) (lf 8265096191712208519192) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 7527172407557188288576) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663206) (lf 140754334629998) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552835723) (lf 548904) (lf 8560226106682844512324) (lf 112711552835723)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 8707908115977032499214) (lf 16577896633) (lf 16577896633))) (node (node (lf 10256777044238889312274) (lf 954857684640227372) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 138001863180320) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 8781397859094644441110) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 6346382606463792283672) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 7527136367765052981292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 1107999865461932064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 774708756306296856) (lf 8707800042780114944038) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 774704900767809564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407022094) (lf 9298077857433082495048) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1657385143260479568) (lf 8560117989505461846028) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1171597) (lf 13422362691) (lf 8707800060372300988486) (lf 1171597)) (node (lf 9076626847213796245654) (lf 116559910174766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256153) (lf 1130493676355878932) (lf 6510256153) (lf 6510256153)) (node (lf 1040507) (lf 1098959680723746836) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 1008901980485435432) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 17181138976) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326231) (lf 8707908120375079010326) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 109961363914776) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 9371954890327439704108) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1130537660042870852) (lf 16040911047) (lf 16040911047)) (node (lf 3424597) (lf 7231871364596804927524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 1008913529116033048) (lf 8781532985775163473976) (lf 1630343)) (node (lf 12282388627) (lf 7379508363183486566428) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 8707538820807587446798) (lf 16980549861) (lf 16980549861))) (node (node (lf 29138736029715) (lf 17046986878) (lf 8781695128555888640080) (lf 29138736029715)) (node (lf 11511056563710617518104) (lf 112162400469046) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 8560117993903508357140) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 1144019866924638272) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 918839882200645672) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 936839987327189024) (lf 3326245) (lf 3326245))) (node (node (lf 7046766631) (lf 1008889885857480728) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9371954891426951331886) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 140750776918086) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3309943) (lf 1153049058962374692) (lf 155659)) (node (lf 103915460010125) (lf 9297978751853001097240) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 1071986464089030764) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7453250302387237781643) (lf 918841536836894748) (lf 1153051259327840312) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 11543085096) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 140754333827084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 7231952417295469838350) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 138549404860456) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 117661435084876) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 1071941933532561430) (lf 8389369885) (lf 8389369885)) (node (lf 141304224555201) (lf 891795194289324054) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53328528777241) (lf 1135023665269669972) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 1144031961552699432) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130538757541249062) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1098986069003108384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 8560172046994641551398) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 94568469331996) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 9298059838636526469184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630382) (lf 738667307118886924) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11611119757) (lf 13087637548) (lf 1153035866970128452) (lf 11611119757)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 1130531059349127182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985321) (lf 675621310113693716) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834835) (lf 1135001675037114412) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 864785690750451752) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 114359611818016) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 8707691947592964833302) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608610) (lf 7526974227183351070744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 9298023798844391161900) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 140754334187576) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 1099005860212703264) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 810737553325326360) (lf 8781695105466144456742) (lf 13221666949)) (node (lf 4362461225) (lf 900805692213231644) (lf 4362461225) (lf 4362461225)) (node (lf 663629) (lf 9298122893429356281928) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959807116) (lf 14228414548) (lf 8707908146763358076998) (lf 13959807116)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634328) (lf 882790749048438804) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056427) (lf 6789140490831622602772) (lf 2056427) (lf 2056427))) (node (node (lf 31338296188951) (lf 900819991971561526) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685058205) (lf 864790088797028392) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 1130494776941264932) (lf 140752589652176) (lf 140752589652176)) (node (lf 3473693) (lf 1153051257046138902) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 7822284274044454305838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 140754334285892) (lf 15503777959) (lf 15503777959)) (node (lf 3293529) (lf 8707610890496253411364) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 747682759690207244) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 891790796242812942) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 107213926793256) (lf 9076861048134287851600) (lf 46732801187861)) (node (lf 12416639157) (lf 138550679928886) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 137998775877654) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 7305793440084505690132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1286173) (lf 1135017065582231619) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1135012667535654952) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 140754334023716) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 1107976775717404704) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999397) (lf 6715389545532692463640) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501035) (lf 1062963871671484496) (lf 8389501035) (lf 8389501035)) (node (lf 3342691) (lf 8781532974780047196196) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1153051257985663012) (lf 1138821)) (node (lf 846771849111306380) (lf 8265006119719660945432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909419) (lf 1108015258624950299) (lf 909419) (lf 909419))) (node (node (lf 9887652997285959254020) (lf 963877533110681628) (lf 9076897063737167347768) (lf 9887652997285959254020)) (node (lf 9002839869819446395028) (lf 12885426216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1130493675953225742) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 7305793436785970806798) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309074) (lf 810742501865848876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 117661971955796) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 90170355646496) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 1107967979624333334) (lf 3187075) (lf 3187075))) (node (node (lf 1297089471455658008) (lf 1008923977362178134) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1614019) (lf 9371729710346070769708) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 891813891691561016) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 1044943972181000224) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 734172511369134104) (lf 7674737338654227218470) (lf 4630618117)) (node (lf 131404458746023) (lf 105563585773596) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436432455) (lf 9298077853035035983936) (lf 5436432455) (lf 5436432455)) (node (lf 909421) (lf 1107962482066194444) (lf 909421) (lf 909421))) (node (node (lf 112710479093893) (lf 12080930868) (lf 1153049061109858372) (lf 112710479093893)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1107970730014720014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134952) (lf 747678904554356756) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782161559) (lf 864786796906020910) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389140541) (lf 1008900880973791272) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 138004547862560) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 9297861658262689251352) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7896107278036934131756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663)) (node (lf 3440973) (lf 1108015258624950304) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617368583) (lf 900803493190197272) (lf 9076870032243798425638) (lf 2617368583)) (node (lf 368681) (lf 1008892084880736284) (lf 368681) (lf 368681)) (node (lf 5436448841) (lf 9298167931624653324364) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8707754992490189996044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570224147) (lf 14362001475) (lf 1153049061244076102) (lf 5570224147)) (node (lf 35737953558553) (lf 112162266251316) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 936833944576983060) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 9076536755975767752724) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214797333) (lf 918841539252813888) (lf 2214797333) (lf 2214797333)) (node (lf 16980091037) (lf 1008905279020367912) (lf 16980091037) (lf 16980091037)) (node (lf 827427) (lf 891802896575283236) (lf 827427) (lf 827427)) (node (lf 3211553) (lf 828752495148040224) (lf 3211553) (lf 3211553))) (node (node (lf 1035927981531652258) (lf 783709901133512728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 7527172397661583638574) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 1130531063107223622) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 1153012775078117412) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 107212853018652) (lf 9076689898154307928120) (lf 1646727)) (node (lf 64324987297813) (lf 8265006121918684200988) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 1107963581577822222) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516071190675) (lf 100066497314856) (lf 8781713156148537688168) (lf 99516071190675)) (node (lf 106115288703129) (lf 116561118134336) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 7674737328758622568468) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537050976269) (lf 954875276826345539) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 963880277192015912) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 936849882931986464) (lf 3391797) (lf 3391797))) (node (node (lf 15772000427) (lf 7895981166252251250712) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 7896071253637961613364) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1098992668690514000) (lf 7315497005) (lf 7315497005)) (node (lf 3309929) (lf 8707755005684329529380) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 7674674288259443916838) (lf 1204359)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 9298059833138968330294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 140754334613612) (lf 8523735143) (lf 8523735143))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 8707755023276515573828) (lf 10537246859)) (node (lf 31339772698647) (lf 14362001448) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667591) (lf 1130504671069667342) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 7674737325460087685134) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 900814488306475052) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 123159664394326) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 101165472088096) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 140750776483872) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 13087473688) (lf 9002902911963730853926) (lf 1155205)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 9371900858127027437632) (lf 7449665551) (lf 7449665551)) (node (lf 7315726417) (lf 8707601870102859120652) (lf 7315726417) (lf 7315726417))) (node (node (lf 1215997189164187654) (lf 12214362166) (lf 9076870048736472842308) (lf 1215997189164187654)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272585) (lf 1130485979774369812) (lf 6510272585) (lf 6510272585)) (node (lf 140753999036600) (lf 936830091722489876) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 963870386017198226) (lf 954870335063883822) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094009373) (lf 864786790262095912) (lf 4094009373) (lf 4094009373)) (node (lf 6510223393) (lf 135247849324571) (lf 6510223393) (lf 6510223393)) (node (lf 3293461) (lf 8560181045397803286550) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682631049378) (lf 95667712540696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 1108019656671526944) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 954852741401444376) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 3691421747) (lf 7822194192156302082076) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 698136016963354636) (lf 14027432137) (lf 14027432137)) (node (lf 16980549875) (lf 9076861010750892507148) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 15033983072) (lf 9076870049835984470086) (lf 12013723795)) (node (lf 31339638497305) (lf 138550545711156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 1062934734143586324) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 9076545763175022510100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 954863182198259752) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1062939679260966944) (lf 3195173) (lf 3195173))) (node (node (lf 2751782949) (lf 900803493189976088) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 7822338317239982850094) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 8560118002699601379364) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490135173) (lf 878297595318222876) (lf 8781587028970692018232) (lf 13490135173)) (node (lf 101716973740197) (lf 7822338307344378200092) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 65428660084791) (lf 7305649321597894688782) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136283283) (lf 112155286634531) (lf 9076870070726705397868) (lf 117110136283283)) (node (lf 864792845495992472) (lf 139650862661696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 891797948437413910) (lf 6510321741) (lf 6510321741)) (node (lf 17249067261) (lf 9076734914359372414996) (lf 17249067261) (lf 17249067261))) (node (node (lf 85837127663780156267462668) (lf 1008918479804039244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 954875276826345512) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1130517866820010022) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1098979471933243424) (lf 3424567) (lf 3424567))) (node (node (lf 8633859947400709554314) (lf 7895990173451506008088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 7822320306140008218676) (lf 630859) (lf 630859)) (node (lf 130307900154029) (lf 1062977065811017832) (lf 130307900154029) (lf 130307900154029)) (node (lf 3482023) (lf 8560226089090658467876) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 1153035864822644772) (lf 90119)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1130537662458789992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 900805692213452828) (lf 8781695115361749106744) (lf 11476770955)) (node (lf 101716973625493) (lf 9371900838335818137628) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1098963530625744908) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 1153011674090078222) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117108257235077) (lf 116561319460904) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 138551887888456) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701)) (node (lf 141304358772929) (lf 9003074038853966594068) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990895282651873420) (lf 963886874261880899) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922744) (lf 1135023662652096552) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 1071947981182058534) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 1044942872669356064) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3383707) (lf 9076626837863919976486) (lf 1597579)) (node (lf 7449468967) (lf 9371900836136794882072) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 7822320312737077985344) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 1130538762775740532) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537246853) (lf 1597480) (lf 8707800059272789360708) (lf 10537246853)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 936833944174329870) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001705) (lf 1153049057485979662) (lf 17249001705) (lf 17249001705))) (node (node (lf 84023517546404981246148614) (lf 954870334929666092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1400987) (lf 139654889193596) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 108856349032475) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 9076545764274534137878) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 7822284272944942678060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1130534360702631992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 140751447654432) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 774702703288090648) (lf 8781587019075087368230) (lf 11074117765)) (node (lf 3154485289) (lf 783712100156768284) (lf 3154485289) (lf 3154485289)) (node (lf 1712209) (lf 7896161336625625464904) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 8707691942095406694412) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026924173) (lf 13423370312) (lf 8781587036667273412678) (lf 14026924173)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704851481) (lf 747682760227078164) (lf 5704851481) (lf 5704851481)) (node (lf 2072827) (lf 1107966880112705556) (lf 2072827) (lf 2072827))) (node (node (lf 18143619768341) (lf 1008913530995081268) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 1135002771930857512) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 17180876832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375389) (lf 8781695096670051434518) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952419553314) (lf 112160387203096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118210990497927) (lf 7896026214343152943150) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015)) (node (lf 3178841) (lf 7305658340891777351716) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134610055) (lf 1134996726496591896) (lf 9076680890955053170744) (lf 10134610055)) (node (lf 16308953267) (lf 7896017197248293535772) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 85221546655756) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 738668406630514702) (lf 16980549845) (lf 16980549845))) (node (node (lf 29139004497941) (lf 17046683715) (lf 1153049061915164752) (lf 29139004497941)) (node (lf 11511056563710483300376) (lf 116560447045686) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827019) (lf 1130538756333289492) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 8707691946493453205524) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 918844280247222339) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 954868679756480552) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130534359360454692) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1044926379994693664) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999399) (lf 1134990677302902808) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047094345) (lf 7084369478396991160372) (lf 7047094345) (lf 7047094345)) (node (lf 15772246187) (lf 140754334302278) (lf 15772246187) (lf 15772246187)) (node (lf 3539297) (lf 7674728330355460833316) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3342711) (lf 8781713118765142343716) (lf 548883)) (node (lf 130304812884133) (lf 7379562404179991855128) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 954852741669879836) (lf 9003083065844430651448) (lf 1155085)) (node (lf 6936804533563976614036) (lf 11677319208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 698140415144149006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783975) (lf 7674674275065304383502) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136348821) (lf 139651063988264) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 936831191234117654) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293661) (lf 1135023662652096579) (lf 53330676293661) (lf 53330676293661)) (node (lf 581699) (lf 1135030259721961512) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140754334040102) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 1107993268392067104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3506559) (lf 8707745999584586399782) (lf 1089541)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 7822338327135587500096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 882782497342226444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758603405) (lf 11678277678) (lf 8707908145663846449220) (lf 13758603405)) (node (lf 105015777091751) (lf 112161729380396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 1062934733740933134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985273) (lf 6789077440436839301140) (lf 17248985273) (lf 17248985273))) (node (node (lf 118207768879251) (lf 1135014320024813612) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 900814488306286632) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 127553751547936) (lf 1040479) (lf 1040479)) (node (lf 3260685) (lf 8781478923887937257494) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 7822122132363240767512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 9371810775139363586092) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 891820488761327684) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 1108013059601661984) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 864780748853870616) (lf 1153049059096592422) (lf 13221798021)) (node (lf 385065) (lf 918820090991149084) (lf 385065) (lf 385065)) (node (lf 6510223433) (lf 9371909869724328706120) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 8707745985290935238668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 14227767363) (lf 8781695123058330501190) (lf 1204243)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549285556453179416) (lf 1130511268542185492) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2072701) (lf 7305649324896429572116) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 900825489529700416) (lf 2214797335) (lf 2214797335)) (node (lf 16980091061) (lf 900818886352863272) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1130504672546062372) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 1153052356557783062) (lf 3490077) (lf 3490077))) (node (node (lf 100617059360903) (lf 138548666662936) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7896071250339426730030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 936857584546742342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342681) (lf 8781397866791225835556) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 31339638464533) (lf 7379562406379015110684) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 936826793187606542) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980732527781374738436) (lf 95668450738216) (lf 1153051260938453072) (lf 83418980732527781374738436)) (node (lf 106115288719513) (lf 139650191573046) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 7674728321559367811092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18143888187405) (lf 1135017070347386952) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325175) (lf 1144019866924613672) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 828753601303609382) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 140748628738080) (lf 3309863) (lf 3309863))) (node (node (lf 7046897705) (lf 7084324427007554584600) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 7379562419573154644020) (lf 14027399367) (lf 14027399367)) (node (lf 68726792478797) (lf 1130533262801600592) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178857) (lf 1153029267752779812) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1153052357497307172) (lf 1204357)) (node (lf 1062952877763674276) (lf 7822320290746845429784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 7896071254737473241142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1040495) (lf 1108015261108060268) (lf 1040495) (lf 1040495))) (node (node (lf 9887797112474035109892) (lf 1008895937198424092) (lf 1153055657374416952) (lf 9887797112474035109892)) (node (lf 9002857884217955877012) (lf 13422362664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8560172033800502018062) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 819749701120606252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 137999715434528) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 7305649325995941199894) (lf 3260675) (lf 3260675))) (node (node (lf 1297089473536073752) (lf 1144031961552699459) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 1062958370958917664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 878287699444989976) (lf 8560181054193896308774) (lf 2483200005)) (node (lf 131403384938639) (lf 109961632350236) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747527) (lf 7896161332227578953792) (lf 7449747527) (lf 7449747527)) (node (lf 7449944145) (lf 6789140486433576091660) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552966797) (lf 12080144436) (lf 8781713136357328388164) (lf 112711552966797)) (node (lf 135802102669463) (lf 138550008840236) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272597) (lf 1130538755930636302) (lf 6510272597) (lf 6510272597)) (node (lf 1153056760913526968) (lf 828743699054985236) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 1135001672419213352) (lf 4094074925) (lf 4094074925)) (node (lf 139653010940118) (lf 130852286480416) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178773) (lf 7674728322658879438870) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 9371648634557661675544) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 9298059827641410191404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1044942876092203076) (lf 7986798631) (lf 7986798631)) (node (lf 3457357) (lf 140753326932000) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 1153052357631524902) (lf 4764852231)) (node (lf 532525) (lf 7084324429206577840156) (lf 532525) (lf 532525)) (node (lf 6510223437) (lf 9298122900026426048596) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781667380) (lf 1153035863212032012) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10134659219) (lf 14362894422) (lf 8781713137456840015942) (lf 10134659219)) (node (lf 31339772715033) (lf 116560312827956) (lf 31339772715033) (lf 31339772715033)) (node (lf 778315) (lf 1130517865612050452) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 1153011674492731412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410069) (lf 954868685058244672) (lf 3825410069) (lf 3825410069)) (node (lf 9298023808193998979228) (lf 864791188308672552) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 942183) (lf 1130512369127571492) (lf 942183) (lf 942183)) (node (lf 3244321) (lf 891802890870751264) (lf 3244321) (lf 3244321))) (node (node (lf 1035923583015338118) (lf 810731499300388888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 7822320302841473335342) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1062958374113345606) (lf 15638257865) (lf 15638257865)) (node (lf 3490139) (lf 7231952429390097743908) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490135175) (lf 774708756574732316) (lf 1153030368606601272) (lf 13490135175)) (node (lf 93089501971846011145191444) (lf 7822320292945868685340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433477) (lf 891797947766325260) (lf 7852433477) (lf 7852433477)) (node (lf 9298262528114529304756) (lf 6125057700878335901710) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117108257235091) (lf 105564055535656) (lf 9076861061328427384936) (lf 117108257235091)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 8560181044298291658772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129237020685) (lf 954875284275494988) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543137) (lf 1008916274136809512) (lf 4362543137) (lf 4362543137)) (node (lf 1990851) (lf 891803996086911014) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 1044936275599491104) (lf 3424565) (lf 3424565))) (node (node (lf 11745452171) (lf 9297933715856727310360) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 8265006135112823734324) (lf 15638012101) (lf 15638012101)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342697) (lf 8781541981979301953572) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 8560118003799113007142) (lf 1335431)) (node (lf 1062952877763625100) (lf 9298077831044803428376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301381) (lf 8265060179407863906358) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 1130537662861443182) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988683) (lf 1144000075715338268) (lf 8781541999571487998020) (lf 11610988683)) (node (lf 65424767508519) (lf 15033172008) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839052823) (lf 882790748645785614) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 8560181040999756775438) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447000599) (lf 900827139401121836) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 138552827412566) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 138001057775648) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1153011674626949142) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1144052852273938499) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 1044949469739221024) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1220741) (lf 89620398538776) (lf 9076689888258703278118) (lf 1220741)) (node (lf 1071952929991475342) (lf 123155772080156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407054918) (lf 8265105220901695832128) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 893033) (lf 1153011673955860492) (lf 893033) (lf 893033))) (node (node (lf 11745222795) (lf 12886237248) (lf 1153052359644790852) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272537) (lf 85222083526676) (lf 6510272537) (lf 6510272537)) (node (lf 140753864818872) (lf 1044916484389994516) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 7896026202252887867526) (lf 1144021519413788718) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107757) (lf 900815587817930792) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600452128) (lf 135250333057056) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 8707754997987748134934) (lf 3162391) (lf 3162391))) (node (node (lf 1026915284114751620) (lf 98966247473176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839069255) (lf 9298113870836938735660) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 1071964473856475204) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 140753863868448) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 954846689523949592) (lf 7674728341350577111096) (lf 1171591)) (node (lf 12282405043) (lf 7895981168451274506268) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1130481581190922252) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 6051198666989325418510) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 16912769148) (lf 1153052359779008582) (lf 14161207443)) (node (lf 35737953443865) (lf 139650057355316) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 1130533258775068692) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 7231952420594004721684) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393367) (lf 1135012670153392192) (lf 12416393367) (lf 12416393367)) (node (lf 8523358271) (lf 963870381587218472) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1107975676205760544) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 918817891967893528) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028807) (lf 7896125293534955274286) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 1130537660177088582) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 8707691955289546227748) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646745) (lf 810737553593761820) (lf 9002947957855609290808) (lf 1646745)) (node (lf 101716973740181) (lf 9298077833243826683932) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 1130531059214909452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975031351) (lf 7674584203072756809742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657349) (lf 112161125400616) (lf 1153052362329145452) (lf 86321931657349)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002337) (lf 8707908119275567382548) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103914386137229) (lf 1135019264605519939) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 1008918473160097832) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437)) (node (lf 3178809) (lf 1107986671322202144) (lf 3178809) (lf 3178809))) (node (node (lf 1417261) (lf 9371729699350954491928) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195253) (lf 8707800041680603316260) (lf 3195253) (lf 3195253)))))))
set_option maxRecDepth 524288 in
private def p34802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fe2bf85d4a4ff47fc3f7527d887a400293dc2b7200949e611381c8a4ef06742d7855ca4070e342c68477075112ce1cb83eb240512c625884e5096549d6038864aa4e7119c25752718c9216842bd526f88f20ea2933d26324ce049a936c14d1eb144661ca9118a4d70a9492f5269871e0f0c0919267a4a21eaa932c49f1431498e2da84a5078549860308080858f172403283ce858b0b1418c82c6a3df066c8f7525f833a495292ec19d044a072405e876b24b7202439a5259802e004c09c5257802604ea92ac5af00b2072a1e4c397079105260ce80d102920a740e5812724a71db4928c7f90e850a6603583cc852b0a641888294a49f143c926c5310a8945c603891708283040c28d848e827b050400e813c8e7b1a4c39e524b833e011c0dd4eada4963adc0a88eaca497055c0a58f0aa493035c08846118a1e1512306c6110ac21832923c5ad0ba9491680386a12005490e3509006a4831a842474483840e2e6a158c48309ed0ab615882ad065548fe1b682bea47b035c09d523b8abe15843134ee382b2055477152398b3a454a91bc5ad0b5e40d20d7c19b0066081c0d7523581ae045a914c0fb245148ce387854aa4630da420e522f8e221ad22a6c3950a1e14441dd454b8a9a136c2a5522d855248ae415877d90221df2914c51b2211489e15b84ac830f059c0c3522586d2189a234c4690c9d488e3d387ff902a1ffa378c6f10c4948860d181f30059487e14f81caa43b0da41bf521b844218a290cc01f0af5485e1c7805d078548563b088018ff22002909c25f0655484618a83270429483e0d085c70af548362e3806303ad482e02f80cc8ee720243b952098c5a1fba903c1f1047548166d4826f19c91f1640887c4a407010c1dc52018336459c0d946d189fe1b421d3c38d074d47fe40987a4a3fb47f47b381dd1eb547f60f581e51ea547ee27184f5085547e60cd81ae8da31b0c36851f7871a160c1f183a6a3eb1cb43af51f382de26ba8f8c15508f228928f7c26f0b0a00dc0d851ed8b060f942ea51eb85c61d9c409877ea3d3035c08951e787fa13f420a51e58a2e0eb421551e3867e17dc36a51e18fc61f943c9441d83e2090220bc41709aa10728efc6c70a32199c37251dd86d61be28edc16508f605e2371c51d0dc5046e36386e10dc619242cd857a822b045400b811a8713067c02085a3051207021c3c389061e0e1a8ecc04d0769475603791d4a3af1b2434486f709ca193a8d0c53f0dda20943ee400b801600048d051d5872e12a42e483d0a3a70dc437d51d18b32176a8e7c585035d201e0d08806a39b06842e681d6900f0acc0ec473d86de1bd238ec71d0e791216240848509ed1c660d085c103ad1c563bf87830e2a1c6440387f323971a142a885d4a393099c19551c78cde1aea8e2c25f0581470e0268116a3831d743c051bf804604ea8dec8130fdd46ee38c87cb099d1ce600480010e720b8a37dc6c90df546e63fc8782a36f06840e951b5872a067c027802ca367119c27b473981e21ce43c051b188e6133a8aec0090002457239cc8150e7146be38e8802996332cc65884f6a35b1d743f851ab8b4a013c1db51a98fb61e828aec0f122ba133a3aec8150eb9469e1f691a58b7e46628d1c0d906551d96025828d022d1c7e38f8764811b05ac04651a1899e457c1d4519f8ff21f2a8cec397079546661cb83cca22f17142e6823c8c970e5c8cc42818502168c32586768f83445c3e0519b8bbe18928ccc5cd0799465e2e581d8a32b035c09c519388b615128c8c3510309463e08680fb0059463607b81070059061628d8184a317145c246516ba2d6268a8c4c5c9230f0e5c1e85185a2da14fa8c1c3970b9a0f428c0c16722d5076e0d085cd03b545fe1a38384a2fb144422d842aa2f71e74396c8090e5945e61a48384a2d3059c8b447bd904e1ef239dc7f90e7545de288842aa2bb457439c51758d8e1b8a8b9c8150f3545c62e681d8a2df1d243ef47218e421f028b6c8190fbd45560b39154a2d7147c8b4c347030d459e3d087db0ec5459628e8430a2c70d1489b5161899e457e3cd915d902a1f2205bc51f016d456e3bb88110e95455629091548deb1b2437a5159801600042c183a70baa455e3cd88150fe145561aa8186a2a7177c30451518eee204440e514f8b8618928a6cfa90c6a3eaa8a5c1f1047945262b585710c49451e2af85610c4945163918820a287023c2f591368ff71c843fd5129867a44a28a0c825102d44fe362852f0c2e1ba289ec34506fd44ee17a910e86030c04154513983460694195513783e2086a89ac76710261e62899c6c706a61814372511b8d86446a890d12106f144c63c8874990361d223bac81b0ee944be1cc839b09ed44b60718651091d44ae1cb85c500de0f32894c50d0be61b52893c25f224b07c41a5832aa24705942868178a24320643c8511f869a0404884511d830e060c1a68116a237143436951198b420ee23cac75b0c5b204c3b3462b8c5615a431647258e4a1e523f4c7150fd2157288bc7fd10594456233848e9033206c40c4825904e2092889c08f0435444618882c08e4f209441687270e42205c3e086d509aa110a887c34306fd1d3e1a58216816f059c05b8351030d1c8e391874ea21b114c885c5270a7d06160b38103030944260b38184a20f05942808333031e05e2882c3ff0851) (ReplayFast.packedGroup 6 0x4bec80251c39fb63fc406b92a50f5a1f6c3fa82b907be16b40f791ed248e4bcc2bf86391fce15f48018fff20020e5424485df2386198490752a580c60ae41ef85ad071e0f0c9468497200a0af409f5293880210ba933c1d924870aac19547838fde1fcc40987f90f4a1e0c1e18497027e0a6c949409782de025a0a4cff102923b449219005248b1aa4803524385720f7c24e928d0f4a204c3e384cf08f64bfa3c2c53523a505267f887851f92052415c8fdb03ce0f7c768924320060a54139807f169d490e15c83df03ce4afc92190048f0b3fc415c8fdb07be3b442d6838f0342018c3c28f1901a2127c93383c3200a1eac2e592b48f0b018c7f8814905720f7c7689197200a127494687a510261f1c267847308f611e48018fe70b420e54021807f077105267ed8ed1057216b43c28fc903ce491478c849f0291491615c83df1fb61e147e481e7257e401495288130fde4bcc92252a5833a0ae42d6838f0ece1e940e592a507851e1615c8fdb07be3b442d6838f0342018c3c290050b964c2c78c849f07861eac95ac7f90e864ad4976530b9da23f6c3c2900522d7018c8cb5157807247b48ab926e8f0b0ae41ef849d251a1eb43d287db10261fd43c287c7099e11cc23d847920063f9c2d0839500860eec7ac8473057235640f7837725820b9c4ed80ed22d5468629491a0a613079c90f9307a41217528cbc1a1057a465a933c38f24cd4bf631c82b8856b068415a85cb03a94a860d092a08f87206c3e1526f871a160c9375183893a2dd26adc581200a1a948014739871e4bf2242cd5b1ab211cc39c8273090a400a243c07123050ac624382b0a5f70ae497d85d4a60b0e341d45303833a072a961c19d0b5e4b0a960c049072a0ae42d692470afe15f49608ffea39716bc0ce81cb0ee21e343fb880f23954c0638a9292a5ef068497b52ffa0061abc80352fd893e0f0a97dc581248949e60ce9278a5f318e480052f7856645c297ac06b230d4bce2c09246a543172c95046f18bbe1bc2978c5e109ed4bbe8ab9246a5db03440a581268243058409052eb8b7e4ba61e99198a5cf0e5c03784a9079d4b9602c8148a4fb145c2474ffd8b7e4b7215cd27d1ffa16fc15c83d325bb0e5c03283cca53716ec2ed527d9fe24a6c02f8e7f1ffa49f49728ff0a5373ff494d92dd1fe149f62dd927ca5bb3ff415c83d71fce0f4c0218fdb25ca17042de8fc9200a020402e81e3053e487c0a292dca5cb0ae41eb8fe71ffa0f4c2cb85daa5c7163423e8658a3d70a7c8f5921e8e67204c39952dd8ece204c3bf9292824300fc040400d801a04823c3c8270f0e0c3215cc2b900ca4b7239ac14f0e694b86068814b08f200e407852dd9ffa0ae494d92dca5bf047c1e152dd9fe20e3c0288fdb00c2018c78c8fc9053a16e40a892e2a54b125c14d813ca547164c951528b8ae218a2933c4a50542499a936c29d252d28661c692dc85733ff415c896b872e16fc1f883cc90a706848b848438d320b1224ac15b01010ae67fe929b1fe249b450c85d707ee3f9c15c8fc925163f6a248c49109ba125215ccfdb25a606840ec82bd200a12742da82b90536075c4b58fdb071e4b7476880d7007e3d6495283c300ae39fc05f8377005a210c4298255227a212296ec4790072133c3e487cd102a1f6c3cd880d075215443424a199fe249b44b58fdb14323f24040803f1da2055c96f86a325ba401295fc05d257d28667f881a10b82076404082bd008600fc8028fe71da2127423c8157142e2864233848d09b612aa4b5cfdb12d63f24945d28b25bb16e402e849d053e4a94946496b871e06842e081d903ae0a6c15e812d026a40142da849d254a0f0c02b8e7f00fe25ac03c80bf00594a963d687db101a1a1432392a4a4db3f6c7f8838f1e32016c0a8849f24da3f242dc829d25c149b696e8ff11e3249b424f8fdb02a2175c0d081d925b6272a4fac37704aa284c89e89f4a5bb01fc936cf191fb649b478c8ff125ba3f247ed829d0b72016c1c792e3893e4b861e187ab0ff21d0c09452df9da23f6c801829504e6280a96ec5c1034207647f892db1e32127c58152db8d3212c296cced125af05547ac527b829e3d623d4c497093a49ec09f40ef806a034423c816f01dd1cd602b838f093e0f0c93487a9001a202439a80bca5ab0e541dc52d382b23d62968d2830785496e92d87a8a59f146c0c152cd8ac218a2965c4ed09ce12aa964c34703014b1e1bf92c5862608ea39fc03908f203441d481270f321556409873e8a9f15542a792c3853a072a960c42707754ade1ca8049256d4ab62a985510a9e129493182a10f5a4ab4342427f850a09fc19552bfa51a4a0c90fc19d243d4a7614f829d253a401295ec28b02294aee2b6856f00594ae61c782a524c64a5c941d2830f594ade21383b6a56b0a6c0ec52b38d1215ea958c3e90bb54abe24b83d0a55b1f6c40652ab834207628d7d1af0f414aa634c83d0a54f008c05c52a5a0061ab4803521f8b6e487a951c5df0c154a8615a81d8a53f177c3145293a5260b9294ec4a91e314a6e3599006a53307e4195468782fe0462341c6870aae1a0a94bc19d0b72072a94ac5c1100d4a4e1bb8f58a5230884061528f846e4002945d28b20094a361c785b5093a0f0a945c6a7200d4a2615286a920094a1e8f5925ea50b0a2c08b52838fb61dba940c4e70851)) (q (ReplayFast.packedGroup 6 0xf2e0e9821f00c20f3406b83cb053604e21e5c21f07523fc40a48f5906ee01747e483c1092e0f2c1e98061232e401415c85ad0e2a0f460ac82e4879b0ea47f8814900ae39fc7ac8377018a38ec0e98d591da205bc0a989db2592268a1e0c3a91fe205247ac81d300ba3f2410f8061078204f41598fdb02a648f476843c18782278a1e5c1d307523fc40a480571cfe087c0308d59057202040628043007e3d6471d8fe71da205bc1ec8a4d13ba4b3c0c08b73069a03ac5a741d3843e0ae40af8fdb03de01fc15c83a91fe2052402e8fc9043e056c76885ad07be455c7f38043072a068402b8e7f00c20f2c0978135005a02fc0e943cb87822dd21d4c3cb043e0ea497b92fe87530ae47e481e505720f341f58fe707a63f242d7819d079605148ab91ed1da21fc43f7881510261e6c3b383d11fb60ea40008035039238ec11280c51cfd0f4696983ca879b0f2c10f806125a63f6c09092d887970f4410f80610c960f441e587a11fb50f2e10f83d100c20ae47e485af03ce1d143418fc907a20e5c10f806107964a7415c81e70cfa087c0ad8ed107a20e5c03083cb025e0f342af856f094e010c25983b7005a100424246839f920f441cb821f00c20f2c94e82b903ce0f342af849723aa40142d7921f23961dc43b383e50f1a204c7f387cf101e1dfc25986850d060b9423986470dce0dd42669003200e14e430a47a1843e057c0308d59057202040908043007a3b447f38e3b08f23d641f2816f142e4b3c4d547458102010c01f8fe71da21d0e1f291568cfb3f9c1f287428c2b199c38843d1843e19f47e492f71fb61d140ad80d7007e173430a82b907d63f9c2c183d3072e01848ea83d1200a125c2d587a10baa1c543f982e30ff209b43e591b1022d1e8633e8fc9043e4bdc7ed81ef05711d1633e8fc90b9a0ae41f58fe707a60e5c10f80611da211e48e1879b102a1f24937467d857216bc30a83eb1fce160c1e9821f0e864754802867d007e035c3d08745092e002c2398477022e400c136828b1fb6079c38a82e28f430ae42c181e503950ea610f80d7007e0ae42c1838d07511d1610f80612479072e2d7819d260e072a33ec3d307d63f9c3a28ed08c2b0a6c30a88531f9118561e983eb1fce1d0c30a8ed10536087c03091948c2b087c8ea900507a60fac7f382b90b060e341cb806108f2470c3d0879b0fb620543f587c9099e125c33e83d124ee171430a90008e8b0ae42d781e522ad1d0e15c85af043e056c0af8ed11fb6079c8ab421f9e32087c02d8ff10e86014c73f85cd00c6068497e928f03ad087e3a2874300c605243fb85cd25d1086610c8313043d1d1615c8f190e8a014c73f87430342018c02d8ff10b9a49140eb47459e3249ec78c87430fea401425081a1029245c414d82b90b5604a43a2878d101e499a922c23725f11e0e1f591988e873c6493d925f1e323f2402c82b90b5e06749229005094204a43a187450ff21e343b6880f039a1e0c341525f9e323f241529005248b491492f5285a406457c26943a98752480c23992852005495603291868f171364186878b0fad494e02c819d25da494c92a52a58b92466292fcf191f9201640a482b91fb61fdc0f3829d07a6497c3b687f90e860544094839725511fde78c8149072e0ae47ed8151254a3f240ce85af03ce0a7492a87710f1a1f3c3fb91ed0baa3f9c2be83eb096611cc26792a9892e12841639004a54b0ae47ed81ef029217340d08f1902a245c414d92a5200a16ac2509300a54b01941cb92a8a4df4abc26751c3807249ba8dec0651fff17148cc4d5b8bbe181a3d2c5ad255a46f4923414982924b648e182b903ca1e9478c80611fe216b41ef8639200205240a2803f01ae4ab440987ef0baa15fc8f692f3200e15f47ff8fe720061b642ef83950912182408b92c125f51e9615c8ff107be470c0a481510f4a4ae46ad8fdaa513167495b47a5833a16b41c792470fde204c3b387a525be072a893c36d224d1e2e3f2878aa3873f240a492891da2470c98552678fea401403181a10572401c35790030c8e1a1431c829b254a40028e1c063028a49ec8e18f18a41b018c0d0920d0b8e08c411a9266a617052497fd2d31fb54bee1a5922104294b5e0ff8094a5a3171c31252c384da045a944d2d702911fd603192a08f531e343b8478384421b9c30f862b200105260a482b91fe216b41c783df0f0605840ad8fdb1e32127c1e187ad0fb61dbc3d48fc90f8f079c96147a980c6068415c8ff10b5a0e3c1ef81490f06056c78c849f07861eac3fc87430f52172c0ec829b02511ea615c8ff107be05243c1815b1e32127c2d6838f07861eac3fc874302c23f6c80282a102511e0e3fa82b91fe20f7c2d6838f0f061ea478c849f07861eac3fc874302524a2480347a98f060ae47f883df029200fc2d6838f00c2035c3d483c30f4a204c3e384cf08e6045c1769194a56b137425547838fea0ae47f883df0b5a0e3c7ed81e70f063c6424f92d125854ab60ce838f0ece1e9495681ca8f07052406b80611fb63fc415c83df0fea079c95f90050b5a0e3c3c192faa55b0f0c14d8497027d1fd67e480631fe205243fa92a1200a12748e184b113c6018c0d082b904b218e4509900105e24a962e381d8a3870acc8ca47f59fe205247ed91c31e320ae42d6838f07be127c1e187ad0fb61fd40f79247255a) (q (ReplayFast.packedGroup 6 0x152a1d2d1290292201c7418e771eae056492f873b1fe6018c1fb83a51fc945ee78b814f24c544a632181489d0744a429e83f11eb539de243873a8faf078c3eb473b8292201c1e9873b1cee3a0c73e86431d023a1c35986a71cf23a14805c1e3257d3a0e1f88e828e77472c39d4fe78b764a7a78dc589010600d4102809922f60e9a39dc1490e763f1c03291da9d9f1394246473b900e497c39d83f11e363d5c0a491291d9e3c5c0a789cd0d66152a767c80724be1cec1f88f5700c23f9c0aa8ece9fcf018440383f107ee3f940a49129074b0f4c1d28ecfa47a3b3a1d2c479007211341d24f1b9eae05248948fd91fce0564936473ba4be052439d806524de402c3218f1aa4df0184937500b83ca402a937c1490c86402a936c37713ca48cc4ed515f88f2052c26743a589a6457c1d25269a47a397a933d1490d3d49962898484a4c7465c4e5525f80fe201a3e3c0590f8d4976145848aa48b1e343a351ef86d20e0a78dcf1b23de3d6a8fbc5c5230d47be0a789b8a3cf0a942509252a3c7160c2ea51dd8a2210a28edc43b230e17147e7500b8876461c2e2900aa3b3160c0e551d5a2e61fc48f651cf8b021752768c0351da1472e21c81489c7716349824c4b9606047c5714807a396201c7318e3b1896399c88e8e7d029e499473151cb9896447471d8807029210e478b8f57029e27128d5c225039145c602191578b2e0eda7eec3472211312e88e91571cfa201c731849f1fba38ec0a48e670a7a312c2a58fc91029455e7ee911d1c76201c0a49157029210e40a48f571fb245c41bb854b0e1e2bc28abc4390d5646aa7eed11d1c76051440381491fba398c8ab8e809e3b127478e51ab9e2e465c5815171a2e23d5a7eed11d235605227e1c6b1091d203e4078fdd03ca3f0a8e1c48d09da10aa8d8c4e70a8946ae21c873aa32f127c2508ff8a2e314f458251579cfa016c24f85ad07861eac8cf84d10a7a399a899c3b7076a168424751298a7a3d5a244c48922314476032919ca23701943fe51118b82176a803c401011940166aa8d5709ed400e14e829f1e391c6e38d876ea00310341d34ff78b26176a7f8c06102753f9e7e381e31fb1201e403801700c204ec03c880780c2467440381490102057c73c84391fb13f6e02a82250b5e07227e5c6430c76402a615d1110701201e0a4880718553b4620691f68c931afc32486bc985701848ce8e6708723d5a409c59d076d201e0308149233a201c7688c2b0a96204c7e4c5bb0bb61c0c8a34c2ba33a30ac21c853d16ee312c0f1849d1cee45ac7424c2b859639f41bb843b0a7a30ac7fb83870b76176c38291469da33b440a44f5983de3fca78cc53d16ed20268a3929a900f052440388090b2e4a6c4094ed18e7610e4741c6431d0139fe04e802c9c7711440a44d598e1e0e1a4eec5bb2335209e381854a903714540c148139026205621c84371d05204e73e843b1fed2046272848e901f07bc0f18fca9017171c0eb480987c20f6c7f2473b8c863fca008c73b0021201e1f383db1fe50f3e2e683ce8ffb16fc1e7421f80ba087a39fc14b0e7d1fe628091da8e4f1b0c39347f780b649a23f6c05524b91fae0b3911c8fcb16bc98440ef82aa03ba0ecc39503b11f8e1ef92f28a9f01642a747db872a49c23ecc38f24c51f5e02e926c8fab066c8e747d38d86478a3e8c44b23cd05e60b281788daf1b0c36b41ad833606b20d9c19b036506ae0cd81aa8363066c0d8417b82ca05ea0bec16502f90e8e1c683a2874b0e341d243ab871a0eaa0e6c19d03990f0e1c783c2839306740e441c7833a071a377c6c50ddd1bae36286ea8dd31b1437447cf8d8644a2369c6c30da51b5636186d48ddb1b14376479787ca470a3a8c7970ea11e263f287888f9b1f943f147b98fca1ee238dc7db0e351f2e3ed87cc8f5b1f6c3d647318fb61cc23dbc7fd0f6d1dde40887768e2f206c38b430d90360c323d9c81b0f651e36413878c8ef7209c3bd47a18ff2202a3acc7f90eb11d5e40487568e572054395471390261c4a2aec7ed0ab913663ec84d88f371f5426c478d8fa213623c4c7d709b11c5e3e984d8861b1e2418640118e2e0042389c71300211c6e38d80108ee315c4304476782ce4b3a3a2c05d252d0b1e1cb82c685330e5c14c44698d9611a20d7c58b035d1b8e36386e28e2b07b48f746f9872a476237bc36922791bce36491dc8dcb01b440346e18b824742070c16901c1193e365864e83fb068c0fe46df8d921bca36ec6c90ded1a0e36486f883af06840eb41d583420752202c399080906060b381808307059c0c1418982ce06220e0c19f038106f60cf81bc837f067c0df43b5872a0ed21ddc395077517a636685e88cfb1b1c370464b8d8e1b7a242c6c70db90f3e1cb83ce84d7069413541bb833e06ea1e6c6c70dc90f2e1a0911a876f0e541db43b3872a0eca1e0c5c925cd0ee6036929483b701c40ed43a9872a46aa15cc51d2265087e1ca83df252e072c3b8857d0f1a0ee43e7847309a5076621183b683a70c8418d82c082930ea47f88149043e01747e482b903a607bc7ed82b300c206840ec85c725f1074e0e983a91fe2052402e8fc9043e01847ac83cb1fb60acc8ca8ed102aa0ea47f8814900ae39fc7ac80c51c76074c10f805d1f920f2c7ed82b300c24654768816f0272037c1e091971ab2268c25584db0305) (ReplayFast.packedGroup 6 0x8a670b8e1b001a404c0cc905102e601042cc81c1069603541148eab00be03140408fb504360c6c89d82e121160ddc0f18b6285c339747da81730696035486c800d20260a1c0af8f0903023d2c258816f093e29e2114d0d91c2e386c0069013033241442dc8173008216640e0834b01aa08944fa90ed019644dc7da8b3f0e6a078c7a5908b035701840af8080833301040319268832f16640df41739f6a035486c800d202601040dd81bf0b32168c0b9808105f21aea0c9c1e5235648248f64173801a404c2cc90f70b5a169485c83d700c6018402f90511e963aac112873481ab436400690130082386c70b83d300fe035485c819321da032406583f91d56397487b80350106160c0b981bb037e168c880920322e61fc421e924721fa07bc0f2908b20a20a0c90641738b5a42e472e80351f6a0034809804103fe05cc0e085a32202480c3cc879d23fe1cb414280951e9605b40b792491e1105ce7da8e5d21720034809834b04360c6c0cb8389050e44047848491030211f40b941979f6a422c1bf81ef02b20ddc4ed4193a1b2035485c807f00ea003480980411c36385c22383fb24d2166482881c1037e0d2c0c9908b03c610e475580c51f6a39742168159081a277a0c9c0d5217201fc006901307120a1c8808f09092211f421c8eab018a3ed40c08e5d02e705548f940d587ee4a5c87b400d801a035406490ed02e60fdc32190f682e7035406490ed001a03140d382191cba08040c990d907b605cc7a59295165d064e02f83eb1ffe43b431d90fc81ab003406a8f4b00c2064c87683f5032e436493b83f52349065e755819321da032c72e8083040200cc00683f501aa3d2c94a80610086065c87b9171080e0264398876303564a7404041978b0a1f541ef81958eba1fc4923419381aa3d2c755800d00c2064c21c843b1cce436206ac00d1d560354876819308724364032843b1ccd064e1f589f482e7047486c84b1093e0f6c5da40d59d56069c0658e5d04323ed4100814f01a63c244dd8161211607a454640d3810608040198053033603440b780950e521cbc39887330e261d643b180bd0aa6064c12691f8801b066c85c81991e96034c0f581dd03d243dc828908b00c6003406480cb07f23aac72e81210d62014c0418f09220209d4731400d83323d2c85c8fb5029e034c0ee905100c607ac87b85c125560a6c0eb822103d2422c01d8591034e43b41f0800d1d56031472e8219085a0b84100840d00fe2ec2006c53d07c2053c00687530f3206549549305240605b478484732202058495e400d80a61ccc2aa800d0179034e85c80d500e6202c7da90b901a63c2423c80d500fe00ec93882011cba032c87681731e31034e06a816101a505ce85c8f0908f22dcc287848d02e313942a240d583323d2c92f89b881a706647a590b9007616441c6819b1c2a386484581510eaa43b406480cb1d5639747da8053010608041bb91f90eb61d7c39987130e5a1d5c05e80d501a6025404c819707fa08a4111817302e214ec3c5475583323d2c845815121720f844dc807f1f6a0ddc29e8b631ab22dda170c4472172069c72e8219085a080420689f0833342e40309295255a4abc72e80c501963aac7da90ed07c214f495b908b06ee056495c87550f0206640b692c31e12056c17052c380761644954826f25831e8c38f81b085c349248ca826d05360b8295cd295007616448b9875d25524c140d88f0908e609b494e9234a56f057c87680610c8610e487b90d907e202020ccc37702b20662957d295255a018401d8591040247e43af87630e5a46a440592a9260a0e9c7848473081a056c8f490ed02da032404a80831d554ab60d3803f007a01e47848e5d043208044e981551f694aa623c9304a53b056c0af908b04de3c22947c47904024a3a94bc3f524d94a560f581dd03d243dc82883b921154a3e0f583e524e149de93b90f6a38309bc38a91c105cd49ee10681baa4ef18e473352718b2247e48b39304a4df43dc936c64321d949a62e0859924c74aac0eb81c1224e06fa92fc14f1f69472e2d281c0a3770d141bf8f1d8636086a742c5a5037d3a0624f87f69cfb052c73dc285093e39e68dd87aa9cef01040dd4e679ffe43f2731c039071a034400892e09cbf10e48764a1980ca25aa4fac43921b1202e1f290f707c20f5c87691a721b1201e16582c5053a2d7a3ecc1010e770d3439cc51f221110ce01d9305036211cc961442d885a137c21943a5846e202a177c49f1e390a1602d8738846b19742bd4127874a1cec40383d3029239dc73e925f05de398c02d849f046a1fd474287d90f56494440a8c951926018c2e3920d25560a6c9768e5f007e0a1473380cd029e05fc09380cf022108d61d28e771cfa0bbc731849f02921cec92f8e7902a220544f18e7900c6171c0eb823513ea399a177d25f074a39dc73e873b100e05248b58e850b6a399c03183d3093a0bbc74085c107ee0ee49558e7b1cf20a6c0ac8a1924d10bbe8b58e85093a018c40a85c725560acc73c815903de278a105c2ef06fd021e10585e3010d45ee2e581d6a25307e42bd4f178b361afa741c0e100590e968e583a483fb15a43034087810e07f21d2c73b225239dc7f9925f1d060e947ec4e839eae0ee43fa917a874b497c8948149100e3a0c73b8ff31eae05641d28f17139627348cb91db8d4e)))) (q (q (ReplayFast.packedGroup 6 0x14849e3427ba2a209ea9e6c52127994f661b882438d2214d436e423f84860c6c11f53d782061d9a9d9c34d27654f56232878ca7a7040c24641d383a608f29e8c5330e064f3e1b88682a23f145488f53cd82024f1a9e5c0af22a94f26384854aa78f0d5488453c5815e060a9d6c51327594f0e2e581d4a78311bc07053bf85f64ef63858382a6a71c1c1a4851326a619f29ddc2fb0e1e0e0a9cdc2fb27354ee61a49174a76f1c3c2a353b586d61c041c147278c2e1c9a9d9c10103014ec62cf81bea68b038c9a253af86d244ea9cac33d25d219543a8882327294eb63869174a757142436a464d8c9a497a9d4c2f707054e9e03691b6837b167c0de53a58d261b729d1c50f25d910262048aad04aa2a5a9d0c7cf273f205c412939d86c61de29cdc347070546060579180a7330d2438592fea72f13f42fa845727094e562fb85090dad4e4e1aa9174a72314cc38185468fa714243e9538f86aa06129c6c46302914e2e35484b0a70b0ff420c53838a66151a9aecb0326b312ec580532b8e124c1a204c409264b096454b4f4f839e48fa375c35f0dd51f0e1a880ad030204049ac47798a5e4d72204caf1068a4e0c51b938516121024582818d0a0214a44e2820b15c60d8c17d86f7070e2b043858b070c320d0499586ec84170d9c1054409a70a2c249c18a3715e20d143bc8b070e1a144c9a5917515824c9430c860515fe142c38685130cfa194436281650cd24ca4976866715a62b8c5818b01067214b4232867f01da1bbc41487490f861c5c0be840908fd1de69c28b09270628dc57883450a1a1c3c994938926960e1c1c28ae3138a0b2c17b831b15a609743bc8b010a1e4bb409e8c4b0c56185c7a7532b9052206436a85eb265602c48dd538985f635629c2caf126670dac1a29332a7072bc49c285150a362c145809383098a27129c3c33b0caa1b4a9c2c34525a54e0e4639359068a04040568180a6b30d44056818101e603fc039922126b14e0622f85110a894dfe054809f00594df612f8292a6f710ac9bcc59d25a94dde12e936ea6eb17c41fe93738daa1ee63dc8412a6e30ff4209536f8caa4c6a9b6c109091d4dae29986ff0a8d4da62f88412a6370cec98d86d2a6cf16841db53658b8e07529b1c51522114d6e1a8935aa6c314cc2a2535f88d603829aec6170dd94d6e28a92d2a6b302b40c0821b042a03fc9aa5357842a4d562cf81c0a6a70dac29983830d4a1b729a8c36b0e0a0d1417d8382a69f0d04286934d8bd61b529a5c34525fd4d2623384aca68f02b48aa53458ca20a4a153c1c5054d4d0e28992ec88870ff42215341a36210ba99fc10905254cf6034802ca563158c958533b85f60e1a393c7270dd94ce602f80c2a66f02c410d533586d64cce3828384a66301bc8ca52678b86499a997c367265b0bc41bf532b8be22bfa994c367264f0bc41c1532586ca2b02991c34925fd1f063e0843ea64314bc1fe85e68ef30cec32a80ed04f21de43bb8723103a05f436b808f0bd6086a98fc61f0dd94c760738178a637454413c45e78dda1f04221408b8436022c2f38404a6330c8410b531788ce122a98ac31b042d4c4e047817ca6230dac3838384a61f1c3c984530d89ae1062985c10f22114c2617b8386a60f19a433e53018cce19f297fc36907094bf61b482409fbb14547ee52fb8cfe1baa97cc70f25cd4bce272848aa5db14c42a352e9866e140c04980ed02f94b9e2878546a5c3172496e47b98f72208296fc40509ed4b6640f87b708314b4e0568186a59f0854964c1f50c0d4af624792b989164ade0268812a56315c4303510f86ce0ba488752af809606ea956c51522d14a76037919c8eaf16443ab529788f2134c8cf80390f3e4aa294ac15b247945860ab847900724584982528b8b3249ee02081bea4f307a43ab5277a4de0fc409a8080a4df0fc488d526d807638548b39202a4d316e40e4525f81b209aa90dc0db0221482629986dca3e701ac7ff4e3b88fa38ea880c49702850e9603483a4a1fb16bc2ea50f7a4360722876c56b251543662d181bc84b7089412d50b98b2e4ac278cc5a51e3139760258e5c886716442194687808a1a1a845c5a5009e498a828c1d7224e4aaa809c04b0b460a340e0500180920ed2253c4a7230d3ed62c287569e97169402783ba9e33013c96a4f09a3fe0a12755c59707e60762244c04d0911076602481d89ccf163c3ab4e5f8b6649e272ec5991c370a1c0e04e1584e2385270cc06f23490fb62df83ec9c2b163c0d84b778b22400253cc3ff0bd10fb61f6829893eb0a0c93d480b80c602023c5c08302de02523acc40d16e11d5e019820123f11d5602c829d26051d4e04187ec8aab168c0e0419580760f640ca81b08453097c1b682c2801b00342aa83ef045249ba39ac4db095d1cce2af91988aab0034032822924ed0b861a59136845328640064173816210b206ac12f01c1003600690d9018a032c72f8eaa801b05cc00690130082397406a81c106960b8206ad0d9045243dc1ef85ad01aa003480980410b4a168c85c91010d7600d4901879923fe0a140d58f4a85c305cc89b821b21b208a487b83df01aa003480980410aaa41441708eab019249b22aac31b0642018c8db808103ae0bac161856d025a4882170c1e5044a2cfa114c0d521b20034809859904520f6c87680c91d56176c2dd843d21f9) (ReplayFast.packedGroup 6 0x50fc20689212852080403d8bb0924351144904937863a0c9c11d881502d205ac0218913005a15d449b86292819511610094298872324a49bc93727fa23ba40ac16902d60f54a1f8043122600b42ba8629281a2444100881487bb2d2c18a83271b86085466a80e509ea138ca1494090e62511c215875907ba0f546db4759a7f6511403d84090eb2348aa22c16902d65112a23c16902d6010ca22c02d27f6228a398c0e5062a0c9c6e182150b261cc495191fb07ee176aa04c327063a5022a14d44523f6190c63e83f707b650a2a22c43719064a8ca21c64318f92d2e18a83271b86085407284f509c60e542b28573169551061008d50a87f10e464f5291887231726e1ccd502d605a48da84f509c610ac0cf8041005a03946e18c6709d6138c2a2853d11b9370e0b58169033e010401691b50b3e4a44020816709c613c4691943f0712370c0e08287199a124c0b7847b112550fe6918315063a0dfc6c88377118550f61cb8c771b5e4a4620688ca9beb067c020802c99ab35ec63d816902ce138c278816b252207940ee81e31bd205246cc819f236a010472e8389005a36cc66a8df5092611f4449816f1a594a460b4816b1a5a4a440cf80412873229c016529198f60c9c0b4831502d608540a4820128724a42a1dc16902d623ac476802ca873059c01f8cd5286f05bc52254358c4a1acc36e543384e22caaa18cc77086e320a6dfc4371b7d50be32e867ca85b1974327542b842a1832a14c40918cd509e35584aea84b164c19184f10bbe15ec35886ab0c9d508e6bd8d731a9610341008bb0a17316fc85c54219b0e35dc21e8c96a3c347848865409847a5022a0fc4791cf1507630585690bb547d68fa8098a837189437e93a4a83316ec312541788ee241a378c5c30de13ed60f58fb4a82b0134924541382d2059c0258112a81f177c907540188f2224a92ec16902ce138c278811324ba04429fbc59d1a654bae2b4860aa57716ac2ea5279836a0852699c421076d338624e8988969710ac305491382d205ac95d48ad8d124fdc3274731864e0c740b585bb0b8208f40614729853e2d2a2c5c39d07a6504c0cdd201074d03964568315064e086c27a84e30b16320402184311b7601049fa891300f6375c0728caf019237b420683d5176103966eb80411ac216440cd803f19ba0e3401781670106015c699816f012a01e43948731134a1c4c3b180e50365244e456891300f63ffa645c07b23e5244e2c58e0d1226162c70692eb1915034e0a380d2991718e46fe83f1190f1024699478b85da4aaa2c5c8ad062a0c9c10d8ce100f613c42718043007e123427a8431190e08142c58411177211e46458fff19a1162e27884e3008600fc2468205005e503c666858b28022ec45dc84c700f227c22c5c58b040a18fc6db878b036649e413a8d910d62370a3c5c75f0e5a032464f878b1a4537260418098991713d4271839d07ae10c45d84c878086010401f93f50c7e31f464386ad1915321e6308c6918e60c54271832309e2321c14b84931b91504e0b38a5b09c613c4076848d17713c6e2088f1aa82319841494ce1862a0c9c10d88ad0c6a33826e4c47d04ea2e6a670c4f502ce138c6418205008600fc2188dbf19c210446e4540f808601046a85405856649626e4ca5b02de34da456c315064e086ca0188ac922718e46fe48ad9b920c54193821b02d20c740b5940527ea24844568241047a06840168913281e18d4641540f8822503a489c395190236ec20680c91bd922b69fa891302d6030c0b4816b281a0684456540f872a18d46df53f5a81e4fd464054059b920c54193821b09ea05a418e84e302d610c41ca802d034208f4a04940d1226503ca028c80a81f08041028d60a81b503411582251b0d503627a84eb09c613c464b940b844e32c2a04c16b0185501e6b98225193d50166368c5d18d208941018912a80705a40b594049b93372418a8327043605a40b59403040608146349405837e067c2b2802ca8070c54193821b27fd24860b4816b1242248c0165401a802103c2058c72a80331ec2088db2915b22b401653ff82d205ac948c8ad25214ff61fb93fba7f607ac0f28d4aa7f735740ee8d7ea52322a40164dc9862a0c9c10d8dc902d205ac6408d83252200b40cf8d610402077447553f78d5a1b72948c315064e086c6e48d83190205ac1ca83971b76375c01a85b900ba4fdc6b082010b2207748fc92910eb54fde2b281bea52318b48d581c9252232ba6e4c4f502d2138c0b581a1005a0e542b284311b9232049fb81bf1ac14fde1ca8dbb0aca171c1008923081a37b49fb8dfd27f30fe42ed53f783d623b26e4c4e309ea0e5421893f90406248c6e493f709c613d41ca84310406248c6e483150be24fec6454dc984060e5418a84e3082218fc6db85f11b924fee49786ad07994fe62b2839527f208144918411037e35429fcc1bf18d14fde31f8c7c922705a40b58913122200b29fac20318d139e624e8e7925194fce049817aa7e30e6c1cb84aca7df16742cd848aa7db13fc89086d4a7d71b342f284f6a7d3068c0d0823aa7cf140498e53e5a2aa01148a853e38a521b140b285010e2d4f861ca8399085119c627e93848cc7198c338857aa7bf45bc29f53dd89da139c25753db8a522bf22f0c51b0e12199c9e344058bc210129e3c3550cf94e4e2909392a2a3)) (q (ReplayFast.packedGroup 6 0x13ac27184f1194e32c421b8ca2967732ac0f28c96927332ac49c8de8966734bc0f28d18948b007c01085bb284924de1528bc691ff0afc0f188ef853a2cea008c01101e1229e34884aa8b17039414c87830b15221601d8591126e1d5a43ec409102b21f41f2881490fb36bc1ef8db6902b0f5c6e9478b8aca159c01647838b3a010c1fa8d328b1720542c58299064e0c543c5819f034208549fd88eb0f0621f410080c9034231b418e93e918ba0894477487d82ce21cc2b7819f18d2024c47f845d2332291447d478b82ce1e2c020803f10fa22144538c69198605bc51548a78f160c541938041042a21f4546803f114e080463048a7910a21f418a83270f16010410a8167114e31cc40a807b07ca1022453c201286d22163c5803f005e20544428c671a464a3c65f48858082345243ec78b008220542c581eb10fa345403d840890fb0f9463d4875893e26223c5c81502d605a401688a703ca07bc2b283971226162c14c80e5064e0c5418e80c9110a21d4230807f042a070443e893d0f1634741bf883d0316063457c478b89c613c41c4828709161e2c23c88d08f171e2c663493d98e63644691816f050e3332442c1e503d607bc4898081127a102459981c116960f646b988851b212d2e6bb88851b292cce0f58c7b148b0f646aa493d9226345468c8d1d0382221617592aa90eb15cc2b2845d0c15205643a9291102921d62c58c7d064e0c540cf8019034208546ae93fb040250ea40ac58b18fa0a64072832702d20c540b3816b102a032465588751a5e24f443e82151aba29141008cd910f200fc016487d864e05a40b3831d02d6167c02081c1122600b4127825910fa221411d910f255529169fd8d5d0b8e07a40698d9d0dca341249ec16902d605bc66c803f005a0e5c2b28dd3007e177c6db816902ce138c278893d0102044c088845d091619cc303493d80fe21ee1eb840890eb162c63e816902d634bc43a816f19b200fca1c48758b1631f41938169062a059c0b58875005a010410a8d5d0402291240ac58b18fa039440a893d064e0c74120887a927b032414c487b8b16380414c80c9239a32ac21e8dd2902b38046db832702d20c7427184f102d635fc11e8227102a4fec0f1859f008207046ce802d07120a1c702849319b211f449e481582d2059c0b58a4711e200b401f8d2f02de33622c5c29901ca0c9c18a84eb063a164c1fc85db0b7617042de8913047a1bec02080c9042a50342c58b491652185c64182011ac9162e193831d047a09545ca86171aca07746c343dd8e160e1214cc0e509ea138c1ee81a1252210ac14c85c70b1620546f4887b255520561ee81a10b160a642e380e502d205ac95588150b3e01040e0802d114e07bc1768d98902b162c1ee829903424a446d980e50bbe13d4271842b064e0c542788215102a05240f5943b166200fc03d8b2f073e182c599859b092524de8b383a68b17190c07283dd09ea138c0d0929108560a642e392ab10f60e9449b832702d20c540b58db7081a00d45a58397005a010401f82151aba336410085910b160f845d84b4b995624e621c8dd290f7171c2ef84eb063a21ea49bc3dd0532171c07285df09ea138c0d09291085613ac18e92ab0c8631f443dc5932836181a14cc29910f637c431c8de890f70f740d0929102d205ac43d8041005a0e5c49b8939081a50c249cc397127124de27a84e30856232a43dc3dd053221ec27a84e303424a4421580e5064e0c5410a89371696173403d9198969713d4271842b169531ee6db81eb1aa12d2ea188939081a01ec5d883d507c6374a49ccdbf1b5d24de0b4816b005a15942b9860a90f707fc488887b10292446020940290f7510c1008fca902b31ec10081488f075104639475980fe176a398c2f3026a1a641614299864e0c741ee85c103ae090495581a102d205ac14c873100f601fc01687830eb2230c40a818b107920566968d29086e34da3c1c315063a4cb23acc16710e11cc61ee85c11fee0392224cd1503d2347214cc3f105310f76224940908920f7418a83271b860854398875910f61e0a3acc3eb23e51cc62248cd51b860c54193821507ba1cc49fd84f509c610aca1e881518ce348c69783e30eb120560b4816b102a21ec64588a3005921ee27a84eb09c613c463b8201200920560b393ff007e322c668943718ed1cc639884488f0722a49484449862a0c9c6e1821519aa039418e823b102a1124a068fe727f61e0c100887b1f6a1d8c8d489111da2501a488c043287521ee65582251afd1e0e6a582251925112640a831d064e08ec1ee83151b8608540b384490ade244443d82010126355449c878323f5112666a8815063a0c9c11d83dd062a370c10a84f502d2138c0b59291085624dca1e83d3005a11249fd8b29040235441f18d5c889313d427584e309e211248d28b4aa52305a40b58395008600b249bccd5102a0c74193823b07ba0c546e1821509ea05a427584e309e205ac215943d005a24dc9fd929107e22d2e5a58d76a5234fec27a84eb09c613c48d2942316970774802493780f62cfa40ac31d064e08ec1ee8dc319aa31dc6368c5d18d20774112881492431bf433e4815872e05a40b5844911de00b2224c4f509c6010c215807b167e11245a043dd99aa0f74948831d064e0f7411d84f516960c546e1821519aa138c40a89370856) (q (ReplayFast.packedGroup 6 0x9142248c9b1b2a10f46d2444989d621f43c5806509e224441fc8ff70b7a12d42248875081124f62ef8449063a1e2c02f832700c608ec032887d09d613c4314893d0b7612d45228075081129163c589110f06019412288751b3a36541ec8d9090eb1e2c032806310fa112415b8875077e05344e54911863a1e2c02f832700c608ec0328013048a033443d93fb12223f9c5a549119af6078c6cc487b8b3e08440df478b88920c74122831506fe13ac271858b007a1e2c04083d3019615145228c608f17162c01e878b122624440b4816b10f600b40d0875927f521ee2c58449063a091418a837f072e032c03f840910f60efc2718a45249a235a43dc24510f6365243ec44902d205ac030858b007a244459993fb034245ac948802d072e21f41cb806102d213ac27884ab027521f603f887c966701842c5803d02d22ccc09d813901021a645ca4b3380c2162c01e878b12261d62522c167118621c40c788dc8893291468c8063048a162c4888448948b09140f18d1c90f713d427584e309e2162c0f48911200921d60f18cf2856f078c6bb429983de07946b7424589d613c414c814502c2057c12282b703424a8494884af10ea01fc1e78815081233ac6948cbf1a4634fc02d941e90eb170417992aa856f0a640af84eb09e20adc43a942724dd21d612282b7072e322c9fd42b7848a0adc3fbc0c50b150ade1228299056e01fc03c89131fed0ade122829902be05840a282b707a621d43c187f71222162a3fbc4f509d6138c278887b19de35748028cc31a96034424f85af0fed21ee27884e3091a13ac256887b1afe33cc6bb8cc70b5a0344740487b98fa31cc0f08c7b1a0a11e424f8b1490eb05a40b583fb236a21ea15bc2991666057c27584f1095a09140b4816b056e102440a8783236a049c63e83db10e9091614c815f00ee017c0318065048a2ccc204829902be01dc02f806300ca0914009816109c613c4633881510f64de41c4848e856f34646bf8d7707be1022122c4eb09e212b4193831d06462914355824505920adca108c21194637846ed822d054a12845e34c21863a13ac37d8c211c420a942528ae8984310f465a849f054a2f1c30f8c20856f323c63b8cfc85330a6415b805f00c601940308cf3191e33f40f28c80856f0a640b4858b007a020448980cb1222321c1fb925d192604ec09c82b71729324e27884e3091a13ac2a28ceb1a0233e465d853d23e1321e9fd86e519de07ac682491184222442640cd05148a31de21e8d0c972b13ac27883f109550a6614c8a23802600f42c5493989d6138c2a2478b82d205ac3c5487b90f621d449c843918fa35da49cccab03c2325a43dc4eb09ea138c27881492852401243acd7b03c237a214cc87b10ea2e5414c805f00c6019408e84eb09e2288a14ccb9510f621d408e84eb09e2020414c80c512724fec1f88a23895a497451181dd024d24e6489811d064e05a4275831d09e205ac0d092a103ae00b412083970ae612d409381eb286a24e25cac87b10ea2e54040929103424ff25cac11d09d613c402f806300ca4fec52286ab096a049c0ee8d7b172a325a43dc8750b3e21ec0df493d8b8618a243dc2112416162a43ac0cb0b1601d4031887b0b3e0704143887490f70c54271921127f6164c2ed86b10d6615a433e860890eb032c2c5806500c601d406487830596138c278859f07120704249858b00a2047427584f1095a288c0ce826d10ea328c6d78cd118ee020c731487590ea333443d8cbe90eb127c0b3814b10ea24f44d84c7d9ba607846aa4c7b9aa207846db4c7399b207846614a2389e2138c24684eb023a12b46bb8d73198e21d624f84790296288a072cc731bda039443a8d6107f237f40f580e518e637b41f78dd707f237f463d8dbb10ea35842c883d325de03946398ded07de375c1fc8dfd18f636ec43a8d610b2200ec1e9816902ce4c14954847319ba00fc08c826d032921d60208c731bda039443a83f91bf921d60cf8c7b1b7603946398ded02d213ac27184f102d60fbc6eb8c7d1c22122c23b8c81282601dc0ad802d1a124fc443a4c8198e637b40728c7d18f636ec1f78dd70b5a160c0cf83d302d20c54191816b19ba00e4954879923fe0a146848061005a15940e0829302be0bb409c4c7d81ca31cc6f683ef1bae16b463d8dbb0b060f4c1c48da1202633743a1916103ce127424f8d831c2e45ac6844c7b81ca31cc1fa8dec81cb039463d805f195d31ee05d8c7d1b0631ec6dd80e5002631cc6f68327062a0c74065823b0436089474293f5154931f603180e498f7321c072806507ae375a072cc731bda032c0724c73996232bc63d8c9318fa320402483eb00ca31ca649cc93088e138c27a842918fa3204193831502ce05ac01e8217017132c663e80c51901324e63e8c81018a31f4640816b008e05a4649819f005a0e5c6584c9380ca375c02f8c92996331ec6574c93887232ba63ecc7d195e023c02f80e4991705a40b58df498fb05a40b58c7d1b0610ec21c8e0d1bae0e5c2e2806523320fc46fe807b005a067c6b08c8383c2228a63ec08f00c6039263dc4391bad31ce489919898db004c0614c698a1a0d0436a4c678f06019440a4b4b972a2d2a630c16902d6102403d807f005a059c44bcc61110220d40c8889698c322fc0c5883898bb01c48e64b95887610e46ed4b4b89ea) (ReplayFast.packedGroup 6 0x50de34785da981b32bc6065435809e472aa18c74b0eee09da8add15b04f150a6335857a8daf14341a086d718f9507e12f8669283d509e273842aa77b0e6c1ca848aa60f0d3c983534d808e01141474383869e4d341c1465b86d2195e1a782f72779154632d85510cad50961b48d54a8470d7c3bc4da18c423682a10c0130225507e1a793ad0799506e30b8fb2a8274fd4020828ea81b0b5c7855409902e0f2aa03c3f120ed500e08f8b1ca7ff119c9fec3ad23154fee2cd8608a3b3476437653f78346068411e53f5851e4ed40df53f38cfe1bba94cc6cd25314fc623393ed8a2e0eb424553e78ad218229e9c51722294f1e120823b2787171c95553bf8a3a24861a78669124146ce28b91b2a69b4d3466c497b92f625f4016410f8cde146c08753a586de4e929dac28f0b460a4a087c10f22294eb6148859f1c194eae01f8112a70f145c214536d8e4620ba36bc7510dad4dae27784e109194d361459150a68b44c41bc532d8a0e4cb22f3c52f0bcd4cf62838333265b03a40bc531f80be018c11d4f4f82623d3a98ec21103114b4e1a5827d25a54c661dd8f4b00920852985c56d0ae6189297dc34122451986236868b0cc2385a977c6171f7545c61a09170a5c7097c15f52a9811e4aa236bc8230dad4b4e104832aa583205c4128caea5670c8410a52978b224a5a954c72318f94a9e030813ea52b090411d85c72523018c955528f87a617526f8c3711be14a0e23d86d2a4e311dc8344db78a3636da0edd3c303b646dc03684b08d2f097c33691270d961a5a934c35b05aa0de292ec3350da549562968d5c8d2f097c893836d0d9a1a5a90cc66f2423042414a520ba5461afa8fdc62323a537c631186211be147c6297931ea3b3365441851cd90a612c21e3c133078e12c28dac4dd09da10c28d5c1a51c0935166a28d49224d468640c934ca30b451463e517190321d242868c7d0daa023c2f582e0a2cf1b340fa832a8cdb0d2c0db866d052144a62338140a1ef143436a4fdb82d209848924ed18a1a0d040bc914507950ade32382b6821703e4085802c9b7f145c6df4e858abe4b32740c5c700da075a731c32106260c9c6f64e3b86420c4c1484e2181ea00b270bc2630c9d37f66fe86089c2317646fa42b7856e3432706c2910526012c0df492b925224ac2bd4bbb8be62eea3c2c6910f093816130802c9bfb166c2c986ba9beb19b435d4df18696449489c82630af5361e28b83ad1b0e122a6f4c23d1bd209026f6d13922520caa6f4c06925553786195913903ea15ea6edc0490775375e2f88fb69ba749541fd4dc380c646da6dfc3ad085136ee13e832a9b6f043c0c44db3850e08626d7c8191b4b0cd46c14da18c4615ea6cec1f514f136661ad91209b2b1c941bc4d918796038c32884909a030d346804d8789da10a26c1c5f1275535fe08484909af707c43a746978af61a5c0e882c09aef17cc7db46978d1a1a5c2bd4d73869a44220c9c5af032535be36291a09acb0fe48884c218b7230826b0c33527d906562c8819498cf0f946334d5d86ca4c7a489c58f122535561a493be9aa3119c9e94671889619c26a5c18d27cd34de19c931c96ef00cc5bb4d33807649c2697c039255134b602a91aa998f0cf46634caf86c632ba645c34f191531f61a08c7c9a5301749344d1d8a0a4e1a68cc3492769343601c8e3a894f17142534d0980c24a52682c35125a5340628d930a99fb144c9b549f5808e27d267cc1e51fb533ce1a3818499d7013c7424cdd86924eb266cc521278d33561fb9170879f01c41e74cd189fa333622b853e998f142c9f94cbf87524a2410a4cbb821a062265ac3410a1a1d2440c8179268a0f2a658c50501d20d040bc4caf8a5a4bea655c53306de1b72653c66f091d328e05693b2993f02bc9eb4c9b869a0612008c0830062004264bc36315c513661fe850309b1324e26d84e5191f19bc9b64c8b8cd2192a643c23d0482021499e4c8186964c641484c7d8a1a05ea63dc51f030d31de30286e28f371a3c95946878b36503a182c30506061e6a0bfc04502fe4a9c3434c738b3e083c0df4433a2e61d742194c6783ce4762630c06101ae056c09f4c21850a4a0c3aa4b4b80c6172c8454a238bbe27562e28624922709d40d8478b8c4a1a441634323853a072a18ec4210c0d0a6603380c2848b127c54e40e5853209140728327063a2d2c489806500c608ec3c5839d102a0c8ca068a8e8f170c7419380e51696244c031823b00e6018403282450f161e0c64f8d7319f22e54112814f13a91e2e27584f1095a0c74193823b048a288c6e7878b1a02127c5a14a2381ca0f6c1f38ca31ba60c8c21d8dda92270f4c511858b1226032c94491991842373c1f08dae98430f5c1ed8db2972b348c1eb8d28969709145a58a2302d205ac4519438969701d454b49118b222442599c59100762cca59dc0b10c0d244601d8910966738ec13a92c0948b16e402e862d21ed24f601d859123f122b601092188647007c01085930bbe16ec2bd862509d60c7419184f1115924461d3916723f10fce1f993f690fb063c4d0487b8b060e9a43ad1850da91fde21083a88f1735ec1128ca68893011c43d4245848a039215bd1af25c50a6602f87f6848b1e2c039878b00ca018c02f8245127a112459d8299056e10f46c381e71c010a6614c8d9c88931e2c032805f127a))))) (q (q (q (ReplayFast.packedGroup 6 0x872336cb630d32097c614866d05222e8ca9585f321b6414c24f916b1e9954fe414881918d1066e834908d1fc617c42f9803b033554f63a4953b8fbe4432a9cc25704b2320459755378a224bb2a9ac511272149c69389096aa670f5ca9655318a2e10c29efd3df220d54be2cb859924de3feaa96d2dd20ed54ae187831107820f3c15f5529887a4192a93c50f091554961a39402aa4713b426f848aaa4314c49a450eba1d611dc8535513aa26440aa8fc6a70d560e1a82dc03b03be547c82d876308ee46a68d483aaaa3f06cc0ef827120b541067fd904103be41daa8ec5170915480601d847704e24802879c149215a43cca8d803b08ee480690083aaaa37052487982712105546603181d6a0a7423480a81df20a5545e0ac8fa0a50b11dc9425421803a5082a8ac0b10431544e23b90baaa1f143ca8755118bea2cda90ad2150aa1543e24584e50a8d3fee7fd83d71fdd5436386867caa17143c88a52f1a7de181c36692f0a8ab0974a2a550986921c341c253b98e164ee2a6ec66929b952063859480a91f0dc437a53f78352052298ec5d707f529e62fc8a78a3e3059c96984e12639352e1a9948e92270d948f844a7806e244a238c3391a9509a61348470864f01bc2534315864e03942f5831504351e9602e87a4990f4fdc6434807823a201a39fc38d0e7d21d627f8874aa0f07ac0ee9042aa0b21c40c6883caa0706344e855019372063451554ff8d3212aaa7ec29129f7122414754f9867e1b4aa7bc4ff0a022272a7ac33d02f553ce09a92daa9e314a455154b5861e0b0a626d4b5117d3126a788c4d096e3122a78c4bd0986315a90cc2f92431035607a80d4a9df14a42928b20a22745143e94cb5996a31f41909112a9db1f7c29f54eb8b9a15ea61dcc3b096e3102a74caf7096e2bd2a73c049076d376e2138ddaa9cb45ac25554e3a9c62dcc25b8b74a9c7130c25e8b84a63b0d2c143931ca9c313b426f848ea9bf0cf40bc54dd869e0f32a6dc319061e0a4206dc0db0225533e0cf94cea9b30d7c6b754d78686487207ec01704c203f49fa4db7869a36daa6ac46b0285534e09c84aca9a30ccc0bd54cf8346085aa66c3c10d75532e2f580e481ab11bc06a54c987520ecc37c85a10529531e2ca8599052153162cb92d486630cc455b54c3950e13144db54c1a982284425f8c36a983131425b8a1294fb140427e84fb14f952fe27e84fb12ed198e1a78663079952f65558cc7146902ae055802ca977167c93d40d584c20352146c3a9051952e627f850109fa29fa146c48d051a122a6f0c34b1bc152de54a818f145552d60c7886c950b13fc28084fb15091bee18786faa9670c6407054b18e92331aa57caf3031e28e243ec87d1386063451a487d832221f2a56c59d0765376e2ce8dda9c4300fc7108080a9570924a4f54a9825a4b8aa53c411176136ee1418dbaa94b098407a80e080d3019c03492e2a94713fc27e8b109c0b44e4702832aa94308ac1128f6a98f702bc63d549f952a2afc1238aaaa93b0b546b042a786c20a9a124d49d151e0924546549d849a094c55254298a36341232fc65f2851516628c94589c8b39140b78ee4a937166c305546f8436012c9aa41bd99d606f4925842ca1ef0d043a4881918fa43dc047946ea9333574a4bd1411b0551de3289476a92b06a45fb54938262073c16246b78b26166c35b46898d122baa6a8c51b1aa1500e28d81868d13500c4e640ff81fe060209fc6890f3622b4014813ea8c70daca3152cd8b764b32a48c0e91811523e30086650c9504961b1867f024a48ac153548d8a32122aa45c82908ca1c5aa44c59b0ced511e1cf90ac816b147c07f80b4a67f19bc99f5365859e0714a239365205132ee28d8351016632ea541c0e71505521e0d48f60a1b343640de864aa90b0d24993c367264d520e12e915aa9030d249804279865e09e205ac0b5030551fe3c7947d904a508aa3dc3350da951e623780e1064a13daa3bc0e304f151d61688278a7cb45449f2811698ab451c6ad4bbb977631542fa8bc2977717c45dd4c7786a631daa17c353285d50ee1a9832aa24750ec89154738b3e181a8adc33922b6141aa38c69124e50aa616882a8a8df17ac10c546d81c6124a34ec69d24e547661af91d888e311c4327522d86c6049433f811f24594fce246848f0cd60eda98dc56f0aea1892094c6550a0a03ac98d41258a5a4fca004c12900120492a2bd1230796038ca2b4a8381d62a0aa35c33b1b0551a628391451a3920c61a088309b2b0b6c9a28d36906320a4418943f1b294c9e3859326a60314649804be58c2e186c5f2515b81da456aa33c55f0c4d515608f9454a8cb09941615463868a0e1238dc38f0e35308e1ad835f18451b8e28e86e2a8c3199c35c46e38bfe199424242358a3a1b8c33e85f90bfe08d2a2fc5bf0af5517618882c2a8b7199c35f54598cce121238dc05d0e3634a2a2bc651222930ae1b387050d2630aaa1fc341287d51561b1867f245a32baa29c21528a3167ca24544f839e08eaa26c2650655011e0f89137042e011ca25c5990381512602081c0a88f186484954458d3204d44218c5d0961510e2cc8218a8834ff427691e4a87f1d2440c912304e60f2aa1ec66b0cbe3682a1dc2750795141e19c850701da05e29b7c50d01da4dbaa1cc35b06f1450e1a0850d0e92206463e91430da9) (ReplayFast.packedGroup 6 0x33c84980cb019239241368e2101c2057c0969413278e086c6e1878318ea35e463c8ca51b62334c0ce8055071a004263ac3d718ea32846ba8ccf1b2600c438dc083033a08940f1871aa1270f4c02080810aba13842779093286a323c78c5093a1260f841eb8dd0a12736c41ed8db48abb0f4c020806501020e5c19484f3033e157406580c9011a00b472480d5223939261948317037607042cf821a8abb0f4c2ae8ffb1c920f4c2ae8ffb17d217143218d329ff7420c19483171b7233ac5f483a90b8a02c4701821b0f063fea399c16f1a6115761f28732839b067432382a50aba1ea40e6473387a60194399908307a601940208397033e416c0e08d81211a0f846f5508d833a09b40408145071a0ca427980c9019632b463f808d00aa00b471080cf19b6004623c8010a107067c2cc8feaa0ef102469850698c7e37ba82dc6cd0d960e5ca7550538d921892820c37705cd40ce70486a11c1515fe36686c925a10c7636686c70afe190c31c8df3063a383a814c6cb0d92172c15e869e8bdf17bc1d150198c7e3762317c6cd0d9218ba7fdc63b1bd53fae36686cb072e517a7c0c4091a49388e711863100192f6e30b8bda9ea31b249854f339e3e18c46d34f1f8d9a2f1e36489d4894b0a942528bc6832701540c94e8787be365a724c3e507ce36d25e3c227178d38fe31c8d389c7b21f44e68e1595f2062c51f4df186ee3492699c6391be532061ef8d2a986b0f7c1f28db098670ddc6954c2f82ae133a616c15b232930a66cb805d1ae130966be805d1ba130861f78bf98812346a317c5c50c5d2fc62e1862e97d31b34365819f072a16942bd4b2f872e1b34365819f165e15ec2d485c523c62d8e31c8dc096b318e47074b2f8b3e168c59785af0c7e3612597c63f239e384a526c6391bb9283e6d187831b3524f668d8cf9192124462c185811b891e562dc81dd1a5a1e5449e47f9869254323e4c4570be221d23d1c34703011e2e23b858d0cb11e0624e85b50d091dfe30c8d6e8ed70cfc2f98874845b1b246f84047808e08b23b1c34f0a264caa3aac74910321fe41e541df83be30822abce7b093e155c26786590ffe1f2224ac061007e12522a7c29d05c61dfc3aa862d0a9d1d563c0877f0ffe18b43aa466d9a5a3724396876a89530f4c0bf822c827f04fc0bf83f7045b16f42ed413f8d561a9c1169083027e14f47c0419b8b72485a09fc6a70d461aac938909720d216340cd822d210612a4724840d07461e7c8cf803502fe16f494284cb028a125c320863b24de423484990770bbe127c3128f330d2604fc01592a689531a9c355822d2106066c351906924e219b4846909708923f8c01d92030f461c7c2c68a0f09521e2c0d844a9a12e11247f1803b24061e8c38f87990c5a16f40d487632052293484984371cbe41dc02c926f09522442526c5df1fee2914a034a0f807634cc3c5c1dd20521d8e8b58f331f0214f40a792848cdb1a9c355822d0c82420a116c17f0b7a4fe20cdc6ab0d4e41a42de83d32a6505fe0bf85970b26166435586a30d4e066c3c0875d0cda423480a90bb045a440a336c5bd0d4e1a8c355857d0bb216642c98597008e05fc0cd87810eba1d8c2b0878b0cda3fba3b1c7631ff619b41eb803b20ee3854870466da0d2430413882030359066e02385970b261a9c336819b0ec742ec1eb90da833719b40bf80470b2e16642be86ab0d4616f43538ffb141e0f5c01d907721c238540cd84770ec617c48d44a0fa14641a48608271040606b43ad862d141e05647c84a0f85ce0b8c128829b1a524a44819478b941e1e2c31a9016941f080c49e49119ea23ccc1168f1e8eab19642ab87548cdb16f42ec92dc845b00ec70a419b807611dc13892151c2905fe33685970b321a9c0bf81e91fdd05fe0bf89110be617c433680470b2e16642ec857d0d561a8c2de86a707c20f5c8798a0f0d324a44820905b1faa0f0403280cb07da3ffc0cd8e3f1d0e3c7c02c9017006a0a7411685b3075644d40e64a0f87ae15f4937952f24024382488c0470b2e164c2cc86ab0b7a1a9c85d905307ae018c95590db0d3249ba336c0470d4e1aac2cb906907ae17642de952c82ff09640bf80472a3e164c2cc86ab0d461a9c12a8bad190208645fc80b1186a1154065951a836700ec0d9419b9fde11dc80c417f808e547c2cb85930b32176435186a7191651646a586e3090a144c12c817f174e130c5d5417f82fe2fcc61781a90bea40520bfc17f0bea2fc461981a908b24e320bfc17f073e130c619417f9fd6130ca4a4047aa3e164c2cc85d90d461a9c023819b185a2d8c9c98c8b28b2352c32586e314de2fbc6138ba3184a03b40d480930bea3b4c0bf8e3c8337011c2cb85930bb21a8c353825916f251646a586e316e62cbc5b885f52a25011ea8f85970b2616642ec857d0d561a8c353866d15e2011c4888b4f03360b4c5f44911808e1a9c35585d90b32164c2cb951f15e2283c5ac82cd20d242347f185f10be62442507c5d92a3e096457840478d4e1a8c35585d90b32164c2cb951f0cda2bc40238259169d011e2ec86930d321a9c35186ab0b32164c2cb951f0cda2bc433c8b0908122c0c507825104ae096459f8b2f06a2011a507c35f0a5a1bac12c8831149919b62be95390cda30445b18e3b04da066c16b8a0f2432309ca8985f10be630945d1834b0162)) (q (ReplayFast.packedGroup 6 0x155c5b983a10022125420482a3089234d2151cc7118fe0a8c632455780060ef41fd42a380b60c8c21b82a318de0e9464242a38872317a143d01300060ef400886c71b120a1c2cf82a31c2512966d489010d9a1b2c18f8325033e16642bd85c10b7a0b046c58e27053e2d6a24dc003029a24040088b71077a1b34365819f07f616642ae412b8006053466b849b26d604ac5be84770712339224dc40b081a337c2248c62874718fc66f412b80060ef400883170d8e0c940cf936b0256168c2cc93b519ca0a8e1fd909682570ef436686cb09d213bc09584ab19ce12744848b7503774c742bd412b99ae1b343648437229e338a001c0110d961b1c00181bb0b5a04ac2d1901326d619dc14482a30b061d0c66583a319ce1a8467443a3877a1b3436584e90d9213bc33c849d0fca12ac4848b8d1992483c30b8ce2854704ac2d186cb0d8e404c9b5867705120c9418b801128263e0436686c708ba181c151412b837616b4001801109c213bc2458911025637142ea87ef0c5a47fc1428cfb074611ec2ab8cce8747371427784e109160c5c1928557199e0e8c4c48d9287470ca418f815f21e627840648155127904ae0dd85ad000600441d1812b09361f8c3f8874322e6480c01a80cb18c5126e2d684a4874706ec00184ef09c2122c2d68011074611dc23c8ce50aae47b46878f090fdd0e8e0dd891109de138424585ad0006004418b86c7064a240c5c380410746155c14981c116a6167c24d84a58e86339224dc5ad071e1f8c32987f10fde1d0c3f491730bde337a1d1c6c917121b1c5c385ad077a1b0427484ef095a2e1424e849f093612646878c5b239e1fc48b983a30a120ff438b8829227d06ee0018c91077a13a427084ef1b7206ec2458e0708ee129462c8557095a341c24f8b8498b3367c7038317064a336c4c4c29304e62d4a0ddcc9100221b2c36385a320264dac33b826d051206ea3c0c5a320260a249b586768007324400880410006404c1c4855504da06ec4c4878103de332a614ccdf0c62338a4c4c01119220104001901307121554136913503751e060088c910082000c80985a30712155413681bb26d61e5c23c879923fe1e044c486a11b5926261de86cd0d9613a436484ef095636ac24e928d13123164614920f0c2e369a3c0c0111922010400190130712155413681ef037736e466d8d9f08f240cc08ec157093a457473c400380823244008831709c20c94277848b000636e470384a5023a341c2ab8293038206ec2cf82a28aaf010418b84e102b647a40658186823b367c23b858d077a0c5c274831f09de047424f8151095a155c16c837f186d12962c680110256336c69787990f3e47fc8cf84a51a0e127c8af44a5808200441948317063e138403090f302be360404080cb033611840c38e491a62125c09e82e91c79000e0088329063e16b448880031b8a1e041428d0f094a43cc0f28d8a894b000c252478180221e9c8b98d2f19ca04ac252c1ef1b5104ae6c482870b3e0a8c957400380060ca418f86c9019208ec31581e5094a3262001c5ad09de13842458c910022000c09582850f561e84881847708f6371c66786470f020a6c15092911b26157c6c45103893e13a41de84ef0956004462391030d7504ae27483bd09de13842458003095632440088329063e04ac8798d1119f6127423b8c472207440c35a400b893a002c73c510380821b1c364846101961c4417b8e48a1e7018c15980c9278e370a095c00319221aea001c5ad00221fd48b58003050a43ca001c5cb25220a6c3fa80110f4e1eac8b992512206016c89a9203000604aa89ac1ef1b25440e8b587f521e707bc67b412b893e04aa73dc1511cf5438614d849718c143062048d48a12f2de45b98655169d424e2048cec9c3f102468f4e1b881234e23f2c05d0fc936260258e1a9333185c4cc4cb39c3e404c6714b3f96f6186459f4c918b3200441fc929b0192102469c843d192132a694582a386520c5c151455d8bae15ea25ac6cd0d8e181a0a6c4f309c210ac224842880231574020814d289650d40088c351ba90a8e065821a80230534a1a80412896004402f806307ae12d46dc414d8aba00440a6831f0652017c031823b0d9218ac1518dd1194a10ec6ee42a3863e0ca411d86c90c560a8c65488ff886e32ca151c6c90c5610f421c8df2829b004402f806100c6157419483172126032c0a682a307b212d46758783043512d618f8329047635d4650822503ca2a3a151c55d0022017c03180612126032c0a6832900420c5c1518d072516086c3c183d719f50a8e0a686cd0d96067c1518d81193216642bd85bb094b10f46c442a3829a0c7c194823b0d9a1b2c274832509de067c1518cad0b3215ec2de85bb059212d465b84a519650a8e112814d063e0ca411d89bd151e138418b8187145e078c1518c7f11fe34c40b7828719b50a8e364831f09d22b3436686cb064a13bc0cf85990af616f416484b5157a2b1c21e82a3245905362708317030e0c7c194823b194a35e467f8c791a56089451789bd151e05bc0a681e519a6365c72e8dd4a12701cc00848ff9a0e360418f832511fe367a008c55d07a600441ca85650ada30d42ed8dd507ae36e2008c32909e600440ce909298eb0a741bb8b56833b032c064808c802301041e98081028a15741948317063e0c94277819f005a) (q (ReplayFast.packedGroup 6 0x764095814d1b36000c5f485a9286a09b400884e9063e0c9427782891bd6420c2de85c11ba237e425582c11cf604746818c6119ad0a260ec812b029a366c0018be900220a248098cd702ae0b9c6f985c50b8e170c6e88c251cf237e2173c12b03b205346cd82892026335c0ab800317d216a4a1a826d0b4a004436386c90c2607bc18e87f32372467c17384d306ea14e43888dfa85130764095814d1b36000c5f485a9002237dc14481ef239d0a2609581d90022000c5f4943504da37dc2c08317029a0c941498d9b0b521fc43f787ff23fe19643238df90b92172c6e88d7d184a39ec0f381cb03364384681414d82560764001943504da2fa42d28011051236246fb8cd708f618bc6f585811a6617142e385c31ba230940a68df88c5f000ca1a82890b4a362427084ef091e3c642eb8be88bdf50d43378f1887eb172c35d41d980060fd400183170b4a33ac19487f703b2086a2f6c6311c3915761a0912118d112961f5911c856f0bb48e3412b8c8604aa0a6c647251a488c32c412b856e000c5f494350b4a33ac274831f09c213bc2f6814d07ee37fc6ea844918fe04ac1c48d8923e2381c2478cdb08f612942e18e09095612743998a80894b18ec701412b800605341fb85ed1baa2fa42d2839500221b343658d9f0bde3604907812a850f471c7a5414d8bda000c5f49435009e3c640a6855d0c5e0424040805f094a0a1a317c317064a19bc14945ef83c64afc21b8e090b86380a0a6c0031e320ea42d284ef071205322f6c003073a0fac7fd455d9baa16ec31d8ddc856f000c67585eb06520c5c10d82b7096b031425242b7800633ac2f58329062e086c15b80c5050d0ade0018ceb0bd60ca418b821b056e12d46ee42b7800633ac1f582b6896b17ac0018ceb06520c5c10d8003096a0fac21d80c5194912d600183a199d60ade05883a8850f10e447f414d9b1249f2095c4371c05000e0018287210604ac223814d0c820e846ec42878256000c1438dd50aba18f46ec4287850e0adc25a855d0d9a2f1c707455d8256111c0a683a0896b18dc09542b7850e0e5c0958447029a004436683290d960c7c27084ef033e37fc6dc84490b3e31fc82d857b081a36042e28e03047a089c5ea8b41078a01fc0f18bdf13f6367c25d82b709162f72143c3970256111c0a686cd0d961384277819f050e12d46dc8e03081617142bd85a31c0e122c23b844709d2138469885450a7a314a25ac63d0255126e110862e850f18cc095c00302560a1c2f584b51952375431a849a896b04ac31f8286893700441f791bd1c350e9e2048d2a856f1b2c3638780850f000c1438db11bb20adc6ea8a4d297607fc2248c79006a0adc6ea858300220e84203887b0f3a45cc39687f11b9232941d28d7903ca43f215bc59f00220ca418f86c907f2359494d8d791bba08f459f81e31bce1acc6cb4287833e0e5c84182871b7237fc2cf905b1b02010403283ef211a0702143c6cd0d92275414342a3a3aa480a143c28705460fbc93a42a380220794610428796c600440cf828716b2167c82d8b2e850f1fc48b980110c72383c2248c85006a1e5c9018cb282571b34363814d050e000c6e890830ab9000e001812b05460e9c24d8deb096a37dc2f680110892167c0f781e51b3635f402087f51b1239246fc82b719ad17b61d380031bde126c2aec63f1bd512d60f783891b35126e001814d0b3212d41d380031bde126c31a8df289371b342dd9052874f1b3436483a72832000c0a683a10936155e3208dfe8937000c0a683a1074e0ca418b86c9094a126c047821b0082451c0df44a58d9a0ca418f86c90c4a18ac2e3823a893704ac1d280c503ca31ba1d3c437000605341d086411c1d0ade13682b68547000c0a686cd0d8e0e9c6dc859905460e9c6dc80031b6a1b343648633283237021d3c0031b6a04ac21b84391b8232841d281e51ae90a8e3038dbc837736d43218db88257000c095814d0d9a1b1c0dd94731b7906ee001812b1b6a06ec31e8db883771664001812b1b6a1b34365819f0c6637042dd8f510af504ae001814d00221b34365819f03760a8c2cc812b081615745b8412b854616640dd812b01c6000c0a68011033e0e9c9b586cb0d8e19dc35186b104da37e46cd847902390e9e07186cd0d96138436384ef092637dc2ab847d0aba17c45c342a3837604ac0718003029a138436384ef0546168c24983a70c7a37dc23e849a874f37ac703840b08fa2df2151c1bb0b1204ac01c8003029a0e3c00886cd0d961b1c364819f054637ac2058b81120223f45c183a70bda15ec3cc86330b5218b470187e9241e170c6c08e090cf61d12151c63f0377000c0a686cd0d8e06ec143d4731bdd06ee09580e300060ef400886cd0d96067c9b582870b4611e45b9890703750a1e09580e326d6000c1de8011050e17441fd847916e50a1e09580e326d6000c0a683bd00220a1c2f7847d16e60fec1d082a2850f038c18b84e1011e10340c48b7d149e11f407680e91c0e2d444ef82f9094904ae27084ef0256404c24582868bdf384c2248c888abb24042ae455788ee2dca143c2870256000c0a683a11bde404c6fb86c708ee126e5c385f116f90e8636686c728e50a1e09590130006053436686c70936102c14385990c0e0a8e2cc86cd0d96067c70994170af616ec21b8e0e850f10342058011050e) (ReplayFast.packedGroup 6 0x3ba090c3e501a200c41cb81210ebe1dcc06580c91ca63a7c100825a82430f9406883970eae032c72940d1872e24444b983d707ca0f84861403187161c4c39b83df07160e54018891106ee3e1a018c3d30ada159401885db12f100c600d802107a602040a280cb01921cdc1ef838b0aca0e5448881ab02423e1c74b8e4d1e723bc402b8083093e03440b780d30062048c7f48741037e1cac96b473787160f4c2b283970042006c1ca87370102032c06488331c963e0c74a905d0356048479a8eed01a63f9417c81c090670e5c1ca83771f051cde1c5871387a621ec4b9438b87ae0f94389837707151c4e1cb871287170f841f283d712fa0e5c1c590c30d6641aa1c5c3e507ae0e5c1c5871392223e521c5c0cb01920f941eb83d3072e261448880ef9d3e0e5c7298083006a15941c58021003602040d581211e7a3bdc077805301a205bc06987371fe61c4c0e093b3106526161f283d707a615b42b283970bb641b24bec911072a25f41eb83df216925f61cb839521460f9486a497b8a2a151a4bcc39512f20f5c1ef906092f30e5c1ca906d07ca41724b9c397072a25cc84d83e7213125ce1ef83db214924e6a8288dc9203199c1ca839b2919229e29a88a6912b0e5c1cd94fe90cb0e5c1cd84ab19c200323ffc977098a216a18ec1730d9e15cc2b28865063a144428a8607111a17c42268fa0863b21940b9854b063a1ffc49c890112e615cc2b68397072a15141fd86250a621a9c4bc8895086e3ee24bcc5730ada18941cb8f99087639b44a386171141225621c84371ce6251c24e889492e715cc2b68397072a3e4c2a283fb0c4a14c47d186a71f4a12744cc4947872a0e5c1fd802b003601fc06287eb0d5a4ef249cc31d118d222628893e090cb118418e81730ffe222428a890112e615cc2b68865127a1894977486588c20c740b987ff1112145448089730ae615b431286171a711ffe0b3888908c224e218ec397072a1ffc4328b95063921961cb8d2b07b22444698431d90ca24f41cb8911063924f61cc839b0a82150c27b48658ffe0e5c1eb8f9c8fff1ffc1cb839510c905ce0b98397072a244449e8f8307be3e1a49ec17307ae05cc1cb891107ca3e52488c3d310f715b42b285da90cb0f6c7c1486193124bea36bd113198d15de28687b918d1135e3fd864482e7135c49e857702e621ec4c541738aee05b4015801b118e0e5c1ca846100fe044c1fd84d702e621ec430854b1d7a055c3598f748aef244449e85770dae145c43249098c2e43a2432c01b0056009c010897b13361b3c2b985652616181c2f8941a8aef24f436b84db0aee229c4ca46d7872a0e6c4844577872a24f446383410a1a00ac010801b004e15dc22e897b1b06208439192fb01c6124433789471a6e01fc4324577927a25e42398173068214340b286cf0d8615cc2b283970aee1b5c1fe86071b0617c440b90c509321e324bcc93d0a462444297899b12f2229e1cb839b114d25e62958994927b05cc286910b12f224f446383950fbe1d2440c8c7d18d2023c2f5845d085925e626b89790fbe1d2440c8c7d082231a24bcc1730a1a442a49ec1730a1a24f429f852312f124f626b83950fbe24f44ea897692f30e5c1cd853f0a4a14a44bc88a71309135e4be81730ffe231c286839509ae27543ef910b1491135e5978a4d02e61ffc26b898a965f231c22e897c949b05cc2868a4d0a4e14fc3ef8a4f8e92206497d847b0795135e26b8976949b25f40b987ff1492231a495c46511a1135e1a0850d0f92360c2f884d70f711ffe49587ff072a15042a18d251a4644ba524c3410a1a00ac010801b004e11749ba897a92fb05cc495c3951f0905ce0b988c691ff0d0c1c2457793161b5c4be440f86be0de20b9c453088e0e541cb83fb00fe05cc207851111fd103e36785730aca181c0b6802b003624440898341072a103c3a888231b0625dc42d80e910f63ae2207cc7d011e15dc658840f10b515de207897682e7111c1a086cf0ae61594015802100360e54013886502e6181c4bd840b1b0617c441090bb0e461acc97d815720c505ce2b9856d0aca15dc1ca86d7131632c43a8882318d21f3c2f581731255103e20583951492103c7c44a49872a38ba4eac7491032364497d49099212122a205c40d081622124c4d14518d124f63a4881925f611f41e54911872a0e6c287890312131234483c65101c63b42481c3950736549a26cc75109b124063648533225d23fe1cc839527c210ac2f588fd811e22168c28c6890f711dc23c8ed08fff0e547c846d787320e541cd851709164e1c21586510bd6023c36b42af855e490a2f1c5df0bc609023fcc55f25d51fa614f8227038d1f9607580e714a11f8e5a98a4901d2275a3cbc06302411e0619f85f309fe1b52399c15705c51b060c589b88cf7103444243ab8e5a1e741d546538ca63c342508f9a8ca7127c24e8f148c5f18bc75c84771d8918be23d84791f19134e21c8e74896711aca59431d863a3e7c1ef8f92863b0f9c1ed8f9485cf52dc54f428983d607a47bb41d983d241e20a6c5df28ce181a095c03b2609004628987f880071b2c366801100060e542d28be9025607640a68d9b051211cc1738deb063a483c699431d896635f40f78dd1257e18e46fc85c31be50b9e0ec812b000605346cd8be90022420c2de85c11ba237e48058d7c8513)))) (q (q (ReplayFast.packedGroup 6 0x46ea424c00b068a15cc2b28849015a46048aa86071e3a215a424c87114922f74446812311ba2cbc5b1853f0fba1ef4412800b16b223e447488cb1aba22cc91880bb10912236005812311ba13e427f850109fa341444688f9113921e6303821890af002c2b98565015a460459f893d0f46181c6d948498c2e110a3bfc70b18ed0ba617491c48de714a46ae417386ca1dfa090c3692295009e05682148043038c0bc401b8e021bca005c0210242048c46e95050016111c09188dd0036009ca4085010ae615943048173125e2e5466394f51302023c5be40278042048c46e8027114e2282013c12311ba008400d88790016111c294876b2902227200dc12311ba0484005801b08ba009a40ad32d05fe0cf43bc89328fff0cf499640278062215a00dc0210242048c46e87ff0036009c05c85730aca182c0158113072a212440a8ec128023e2240ac5730aca182c4248ec11c66205404989269093212426285f5124d21262fa88488adb1c2c6454021a3020082063c4c511a10086091800b08c615b44788121001600ac010801b004e031c3d1811705ee535c061456d868e4cbc478812100162d642b685650056008400d83f901961e8c0df92ab022e08fc17b880f11d923c6005851b019645a2407c80f03d207ac0ee901e91db23b412588f08243048499d485b86d61bd2090c70b00fe002c223812311ba00c448f896f0a4e10243b540ef82be12c2005c0ef00fe002c090812311ba4604a82439796b20e5c7ce84371f75048609188dd08a6002c0908b59072e3e4c7d1843d018a39ba090c399072a10ac5a8842c801703bc1ca839707f615cc2b2860b17ba0f4c1cb83952516052442d812117be431485386b30d5a1a9c2c8907b21d60034a8b800a90b72f7494581490ae61594305870b00360e54013939321de02e442d89231cad2f7e2b985650c1604848774bdd8246114c46e4923840e248a5b8c32916e125a6058842a90af25a42628856906f20dca6c4bd583c6410a5e3d00d03ca3f525cac74917131f7c8854b8786c635ba5c2c70122f1251e1cc8395128d2e0e0908fb696a315cc2b28b510c150486090892f0bea26025bec399072a54c25b9c34526212dc60018216932b292443848d791ae1b1c4ca4b638a5223a25acc5730ada2cbc3124b518a3a18224a3c51f128d2cfe1a3837e965f048c45388dc91c701fc23148b99316238c45c8173067621c43e488cb13160e641ca80af0a3e10c421585eb088e21d24c5c83d0322230a46bc4f91316059c89748a78ee6229c46b4a4d80fe10224eac36b13a9224e28084fb112529260b988e293ab1c149cd48d7907a12fc46b47e18f6e1f824cdc08f0ce12666a5887de906f06440c7883683b307ac0ec499589fe13f44c0436f86de0bc4349945d2651262e28084fd1119261622683fd25b125f6001926292f319a43858cd892ef182ca6e49738cde35fa488cc7b268e24424aac6551d8924f6015801b06a224f24a3c0af085524f60569429022e0602495d3470c152256226938487370e5c015802107362254a6949118c164e4a484c51f2789240e1a7829291f30e641ca860501624592444c519091921ee36381670a4244ba432d13102f1216e85684111cad20ce19a9268902b20540748093109120564bb80e910b51dce03f80ee8e83048c46e47378f261f34375c4530a7d0c7629486ea8247048c384831d0a950e2e774929720cd048e0918827063b118407741238062048c18e846112dd0c760188123063a1184204412391c603bc2a585730ada18942b2838b0a2a251c3a08607072e1cdc09190e921ae10e475447418ae6159444480b70c110e2e2b9856507320e543a0838b11121d7e21580b10c111cde30b88e8871715cc2b686250aca181c46585f107161cdc450438b8e821514298838b0a96232c28485f10a461b0c0b28c69102e1ab446b890307fa24ac3c64741863a03bc2a5838b0ae6159426d850f0a22181c03f870f0d4e1ab43a0875f12aa062c42d475f8be211341cb8395218a43ac4324741872a223444985f1089a43aa39bc44d12111c4e29884aa87170e5c1ca80ef08c20fea12dc6770d7d048e2f888ca824317c42f9892281df00c446340d18a6212b2018c02100360f4c04080d10ada15949fc812301de00c41ef83d701a215941cb801b072a20546dc8f87127a032406583871d2e39340af816105ea3ce477881c101a63fa2077c0ef097a048446b40ef824203bc4ca4121914e048c01883df07ae03441e985730ada0e5423186252302048449c89111f0d048606880c9024600c41ef83d707a615b42b2839700420e5417d94f30bb64aac4bc90b1205a08fc11381e311e103be1df8031922203440188397072a20540778395072e426c6d883d30ada1594010801b0192032c74a8e4b010204847f281c124c640ac0f2822511f24ebc4784121872a0e5c2b6802103d63ed410088f90eb623b4316834519f2082c955902a81df0f4c010801b01020e5c1f28dd5072a20542b685650042006c077906d024207a40f18ff324c640da090c39707ca37541ca881501a200c42b685650042006c0908ff301923a7c47c81c124c64ebc81b822511e105be1b49206824700c44614121872e0f940778121206e00c4068856d072e00840658e5311f2075c10086f711d903be1f280d107a60e5c7ca80c90196) (ReplayFast.packedGroup 6 0x2dc20ddc1c7037636e46f583e1038e41dc0ddc1bb0c8634cc25a81cb80060ca4279831709c21b1c215942a8377071c0dd81c702ba072c31f86411bd5072e0018def1ac637fc0f583e30d5e002c6ff80030d9a1b2c2d38e13039616a42d7857b034236120e5c0031ac600ec15141c78d6605720e1c61b0c2e2f8a0d9c61b17b505760018d6d038606cc6f3815d1c16071c3f18ce9039637342c883d71a5e1e648ff83d11b1e081c0cd41cb82ba382c2cb81c70fc6070c27084ef00863f0c96a41c782ba382c0d98de7038613a427781cb0d56081c25581c707ae1f5c6e641c79a2638ac18f8325038e363c16482a516bd072e0ae8e0b0366379c0e181cb040f1aac24e8e2a8397057470581b31bce070c5ba81cb1c4a16c410387af0f520a5c6c7805d03921b2430f8b7a852f13a427783b90959081e0cd83c31b1e016c1dc8d128397002c0ae8e0b0366379c0e180031ada1b3436586c70b7623ec5bc86b10af638a42be85971b9a2ccc67481cb0f4e066c21841cb807645cc3ae812b0caa06c20aec1b31bce13a436484ef07be072c712815d1c5612ac24e8617189d05760e180031ada05740f0820682bb072c71281b31bce070c1ef85ad000635b42c286a50baa38a43f887ef0eba47fc2538285087a33a46898cb902ba035c03387a5040f1fd46c741cb8366379c0e181cb1b1e1fd400586cb0d9a06cc6f381cb1b1e483c2e381a107be174427484ef1c5612ac24e86b50cbe16846238dcd08f233a43f18b7483970f7c0018d6d0b0a078402e81cb1c564aec93f928c839701740018d6d03c20f7c2d6858521fa072c3f7829b23fe126a0d9c0031ada081c0d98e0b03c21cca0d9c2070fc633a49708e2b0386000c6b6831709c21b1c19284ef0b7e1ac4714829704ea17b46e6849308fa302c4a28feb0b263874323858f0f16201438f85f3036517b60058ce9000635b47148275064a0c5c14b86cd0d96138427785970af6123c23d8944840f4b8471584e9063e0c9427785ed1b9a081c68984af09420f3c6c782c9054a306c1f2926f1c15081e2f692e11c56081c70c8e0a840f000c6b68dcd0b2200ec0e186cb0d8e16ac1f282a30e8647b47148ce90fe20a2c06b815d22e610cc095804508e6522410345eda5c217b42e685bf0fca38ac7058d8f1a26128415292530d0a1ad22f6d2e11c56000c6b684e909de1e8470585850bda4aec3f7862d0fca344c257926b079e363a3f2c1c30faf010c0d545ed8f42382c1f38dfb00ca17b23d0c6cd0d96165c45691988e6749d46c74685891233a20e1cdad000635b4194831f064a07a40e1805f00c6018465c823b1b1e344c15f822511dd070e0e18d8f07a349d46f390c1038f002c0d086cd0d960f7c1eb8e0b1b9a17042cb857a8387000c6b68dad03d2071c68981c31bce1f5c0ef87690eba1f920e1c00b1a2601646d6829d063e0c940e182bf0d9a1b2c1e885c90d0a12a40bf894d0af51a160018d6d1b5a07a43668e0b0d7e319c47a87db1b990f4668981c3000635b46d681e909d213bc71584af0942201a0e3c1c31b5a0c5c18f8381064a071c3b687a107a20f0471582c10b6e0a7c35e800b0d9a1b2c3fe85bf092e1a143238e290b2a15ec3f4894a87a336b40e3876f0f5a1db48dc87690eba070c0018d6d03d20c5c18f83810652379c39983d11c4a08f411387e517921fa61bb8d488fcb000c6b683db07be0f5c6fd8e0b1b9a3aac3c18c8d035e3872399c1c31b5a000c6b684e9063e0c942778e2b058212ac14f8c6119d209bc39943d180ba16e40018d6d03d2126c14d8d4906ee0f4224dc5c30d961b2434f849707860f7c2548e0a838f000c6b681e90d9a1b240e38de700ba34a472f921f044238945f88e2a838f000c6b681e9078238ac2db829f0fd2071c24d8e248bdb3ffc3c185ed1c491f8e0018d6d0fc607a46d647e3800635b40ee84318f2e363a103cdcd1c3a000c6b6832909e60c5c2708c8d043a10c410394a680d3002c1b681f104be449c7ed816b062a4d340168069289d1dce1908313051d013e0278ceb05c2472a1ccc399156902ae00580a101551d7e00580a71cfd1d06016809d02211bae3f287e28a6f530429b45738016167ca074565802e495a29bcc39187e12ec50a439ba95e2c3a1ccca2d031e2aaa1cbca2d031a26ea1cac15f0d79002e3b9800a824720843e6910c80630cbc16d8378801700c40058740805714cc36f400b8056002c461402b8246231c1ca890110ae229c5b183970736136c1cc87dd104a508c015439990ae1baa1cbc8a70a7214dc43d883711d10e564ca839509b60e5c453800b16c614e42b98565107a181c1cc88b9015a0b821cac8a70a720e543af89948057229c480899310d61f7c3a4881500564cf445048158fbe1d243ee882511f220f440a88a0906f114c30b8836805700ac682884927c91d7e68283998ae61594307800b0e222e0a1cac5730aca0e641ca845d0ebe10a242bd4bf107a224a1cbc8a7072e1f744128857284624fa42bc913049a243a1cbc8a70016149c29c8857107a53dc29f8711072d215e46b86ea8247002c091898b11b921262b9856512ed20f622e8946881f0ccc20740c7886e3e92005c8571092002c09188dd127220f4a1480c690af21240188a4c9093212442b899510e31c2c99d4857801621242b98565015a46049a3860705f6)) (q (ReplayFast.packedGroup 6 0x1fc41ba80430b42175438892d507be14e42398d7903be133204bc009092a001c0f085af012e072468f840907ce3a1c7998a0e812f0c9418f8009092a000c18b828f0d420b0400381e1012e079c103821d07ce0f7c66b8cd30f063c7c614421d88123302103c5af0d96138436384ef199e12341f28c6722b219dc60e859b0be2337a0f3c29f0d42339a04bc5af0b0a1c540ab826f0e861d843ae91b90fe20b8c87e829f07ce0f7c3508de31bf2371c3c18f1f1c45002600381e1001235c467a8151012e33242448d7507ca2fe204bc71504de1d848dc82e30d42081a004c00703c2002467b809719961a848f38daa8393332c3a18d92812f12246c983e51c3d00260048097197a122467d83e52125025e38a815704de1d848dc82e30d420a7c68840098b0a13a42778151053a01643e38c6706461da43b683df0eba494438a86a1095e0024244911d19a500266e384a10011001e0018d4d0b5e353c0f384f309d2138436386c909de07246788495198a055c3a18d5300860f3c2d0840725aa11cc3508d171ad60a7c10e876d0e5e1d1498190050002001c02a8c9523e6359c3188d632512025c635421d83ce46e48cf82e506ea1c4429c821f099a40140efc497253907262d781e700060a7402c8c671aa6122466292e50d4212846b541ad81a6025400184f309d213842778431035a353c6a681e7039209d424a8cf1053a016463383231aa60f9c1ef8149200a3c7c3c18d670c62358a0e4c0031a9e35340f381c919e2054414e92868393000c6b48325062e0a442e884f309d213842778495091e331423d8bfd07be1aec1e09004835b025406985d103be125413a81c90d760f040d68d8b08f633220e4c4e109de0c9424a848f04ea000c18b82910ba22ff4a66821c835b034c2d7809503be0784218821d21fa1fc43f7875d0c5a06c40d680010496072210ec003064a0c5c148832909c213bc61a83e707be010c6e88ddf24c21e0c0ad8dd9091e0f3c669842308f631e410e848283bf025406981df00ca174495286ba83bf02540ef80d283c307b40f08d7083bf0afc2048d2b1a3e346c0ef8cec857f13a427784ad063e0c9415f8003062e0a447438c8103da0b241ef81591bbe35e467f854f053a12e45f542c987be06ee6ef82711b2d034e069809502ba000c18b832503761ab414841bb82ba025406982c90d5a0c5c27084ef0376165c0218cd525aa123c0ad8c7b249106ee35380610d5a06ec27784e109160f8c253849b1b520ddc69d44a79be2364a24dc47717fa0f5c8d28c331b2d0f8e27784e109160c7c18b837f17e60c7c18b837f17de13a427791a5095612e45fa42c98d8e0574356809503760c7c18b837f09d2138436484ef0d4e12bc38885450592122c1f18bef17ea12e45f943e38936000c194831708be095c1f182171739126e27786ad09c2122c0018329062e117c1f1821704ae2e6425c8b9a87c71b3436385930c0d0b2622f8cd4837709b43568275007e0c5c27084ef0d4e06ec0ad80d72492045c63d8cd5091506ee36386ad063e0c5c1bf84e909c21b2419284ef058612bc93787110a8a0a5c27784e9095e0c9418f82c3062e0dfc00181bb0592345c6788d4d232e0ddc8018c16837713bc27484af064a0c7c1618cf7019206ea164c4ef09d212bc1388d3b1a1e362c7138377053a128460b4275800609d46a78d6904e6331213ad20504e209d466542978b824a42103c2a11b19071e0018d6b04de339a0ddc329063e08ec6d58c9d1ae21284112893681a70254069815c833b080455540d381a636e40ce907681a7000c6af8d9f03d20c5c19281bb29fa034a0ddc0031abe09c41378e070912336a0cec19d07ae37520cec0031abe367c0f48317063e0c940dd819d04de336c24a8d0724ea34c41bf8d81057e31d20ddc0650006357c6cf81e9062e0c7c192828f007e12540408d07227649d46988d8125c631d20cec0031abe367c0f480d324ea06743508db909c213bc703848b08ee2d4a0cecd811b3e0c7c1928e0905821ca2069c0031abe081c595820304020f8a04ac1c703760b2404a80c91baa000c6af8329062e0c7c27086c70d9232b40658c7f042a061c69882010812034c23e845f0c1a0f5c6ff8db9033a08ec31a862b1c05034e0018d5f02be058468380d319b5025616481c7037603246568f1f1c06000c6af844706520c7c93a823d07a20a5c6c080cb0b6634b43b4875d0e56000c6af8329062e1b1c63f82150066020c1008dc90c6a1d5c1fe80950aee2e4a1f1cc7f251237fa164c1bb05920f8c78f84091c7d11f61cb8ab487c73c7c31c863f1c1e0f943c18dc0859306ec1648c350f060f7c80c42c9859206ec0ae84930d5e1aa421883e30fde18b423e8d8d19f2032465b447d88fa124e00181eb03ca353223ec4ef09d212ac00183e30fe21d748c18d571f6a032c63c42c98376057435480030f2e067423e82c9186a102468b8d43198234940f585ab0e8511f60af940503550676005879700c6068419484f3063e0c94277804321e606747414431800616142c08d6887c743f42ea85ab1b190a5e115829719310f460f581dd1b010f3e27084ef22650b2627484ef0fea12bc1e7429789e613a427084ef044a502a0ddc1c703760a5c16485571bd50b2614b864320d10a5e10386cd0d8e1674304420780060ca418b82152512) (q (ReplayFast.packedGroup 6 0x445476286870f4a09c416289408f4b007c014813a8f4315d42b386370c623af4760845f0c0d1db63b0842502320064014886712921db4088889901ce1e842879391133a4c6c30b8ec28f431d8408c82d913191db608c935b04ae24b23b0c7610eda1e6e9ad825711511db63b08515023215d42b3819f1286257c9ad89190c1217cc9c889632636185c80781a911ed1d863b0886d031622fa3b0c42510711d1607589548577109415d885c8cff15d42b38609033e21fc33f8877035240523a0c94328d62542395c51126811a5e3a48819287e448c7aa467f913217cc43b4425884a0fcc9c488f6884b04641f984250d2e0bec4a185750ade159c0cf807f0bb6253c2e9867f0e0614cc219854b25ce0c9444080cb12ae254430393950432246233fc5750ace258c33f845f2636254430386170be243d233fc67f129d1a5e2b785670342067c03f85db101d19fe4b1931b0c2e11448724425a712257a1f9c25911450e2e2879390855319fc15442ef90da039c45a42d9823221b445a946911bd0aee08c884d10ce51a441a414381d203ac43f41198e12144c08c83552726152c0c384250e124e4c2ba85671255046608c87090a264bb43958839119a12ec4694119803e1c2428992ed0ade151c8c384eb0a964e4416c88b50d8e14e40d180290af206940cf88d311ca0aec19583531152046417988a31176050c34f81a90cfe0bbc7fc41198e1222d416c854b00320464a2c866728b60fcca87411990da006401488cd02321a5a15dc8d310da051400c8029033e0c3c980867d22ea233408c80ed0e820bcc0b18ee11d9a0aec3c1849d077e0e2a3a0c8e511a615bc0d08579033e22ec3a0869f0cfe1ac476a8f0319063b7216cc2cb116a1d143b082d90e12144c1b392ed0e811d8616c834927750b6645f82d911451d1638483c126a622ec16688be8e8315bc00c801f005215e40a1869f02c6518408c4733826a210a397c82f0ef11cae3848513003200a433385e102220c7a394c70926851c7e33391148e2b0ce40c58d948dbf14d4a38469781da3baa343c68705a20b344274687909a0b544a1468588b6152a331c5f31291197e30485d48bdb17cc43345d5840a08047ae45b38342067c7aa81dd1ec50aa612e82a881670db40f8824102ce0d44195826504ce153c05180b30059110e22684428b6309040f0823a8523203c47541df84be01a4365800316e2077c14845af92e60ea490c458f83f229e22bec703086515ee29885738e12151a08dc11b0db9153e0f8854e8aaf07c420e854f847644dc2b982148a9314cc383836b0db913ce1998865081d13be3a4881928ad13362479415091512d629f87e10825129e1af818b065e14346ca449b8a424e4c66c83cf293512262f593b889071d2440c92fb225a1b4a219c515270510c6230854a88430ee497b83fa87eb0acc6e143e38412083c195407d8a6618aa03bc07d00ee00b21eec03526090f3e1a9942f1a9645d42fd80d28237170c8ba85df02350f063498caa874f07c48a5830f042d01ae035919c8747177c2e280d2864b144422f854886470d241ee431f90224b9a098c12d026202aa005c00b1bc10b96005866285c7002c8d542c98016381215fc00b1c41042e005810a857b002c32f4235801608d214ec00b1b410a3e005943c845b002c1164275801637b210fc00b1cc508760058696840f002c64341ed80161e6a0f0c00b281d077e00586868393002c8c641c78016463a0ddc00b26fd06be00587c2832b002c910412b8016483a08dc00b0235034e005857a805b002c01640958a6a1a4436f405185da4712026c0430769000600080d3012a000c0f781eb1a9d001e8bd82c3236d00060039275001604ac0e480070342034c04a80030d9a13cc36584e909c213bc00090050b5a01340ca81af0b9615ec3ed857d04ea491c3f791ff050a0f0c6788051057a30b20d7c4ef09e6000c27484e1200a01342558b74832b001c00084ef09e6000c27484e1200a013404a80d3025607242e88317064a065433c84ab17fe53ec35d4195800e00040018095025607240d086cd062e0c946b585cb0fb60a445a7404d8006125c24e849f1ad640a46784001812a04ac0e48003062e0c940008489051e2d3c0058095000e072436586cd034204ac00085a10af6122427784e90b9612ac02691831b2e09bc669404d838e36aa000c00b01a60254003812b0342174436686cb000216741fa857a800302540698585000e07242e8804d1b46376470985ad248e09c43f887ef0eba47fc35d81b1050a000468583c3092e40a2026c003064a0c5c04a829101a61614003812b039206540dd82750b5a491c02687f10fde1d748ff81af050a387c00581a104e23224687806d01ae056c3a0419580060c9418b8095052207240ca8b71173106560e486c70be63002095c1c901a602540ef81e11f02387c1d381ed258649b42c286cb0d8e16b40ca924704da1fc43f7917323fe04ac1428473040e339433b859b0745081e84981e781ae056c01f843283c3000c2048d1683bf49d400341c9800e034c0e480d3000e0f7c1f392751ba21e0c80c41c9a4ea30d20d6c421256d0576410872308e1025e166943880134b84256400781a602540ae86c70d9206b4003858503c2002424a86a1012e36346b88cc90b561c540ab87430ec21d748e08d75233e) (ReplayFast.packedGroup 6 0x5a40dd831481670db49f481f10476073c2ab857f0f4a0c541958345152a1ebc1b693e903e208ec0e785570afe1e9418a832b065a02cc20e81df145607c4548836d27d21e84550823b039e155c20e86130f862a8c1af84a7106226e437687310a5a2a723e1ca9106da4fa43d08aa128d22a6c286841d07820a3c54f910d08a6149c43a87df0f9217ac3a490f715324beca1a8517236a51b23d7c36d27d207c411d81cf0aae15fc3d2831506560d14059841d03a20b9c36080790f5e08642f183c10c491ebe4be83c1228d1ea61cf85768f4b0db49f481f10476073c2ab857f037605a4195832d0162023c3d08aa1153214242f889850da91b0651586c1152915fe1b681f1047615fc20e41d983b205222abc36d0622099413381bb0aad1e861b681f10476073c36383530f4206ec0b4944c8f430d4c363836d03e20c548e4855683bf0d2c0ef479b8a6a1a4437e83710db904d629a813487c7000c1f1436f8e0a0dba34ec2d128a904d609a869c8edb000c5a5473385e61cca38fc5190e3d1d861a291ee8eb3062c99e42e986ce0ba23a7c50f262d046e18d811a8333000c0cc43c18e060f023a0c59928911c9e2fe8d9c8dff0fbc8de46878a5e1c9a331c00325a50876176821c8aeb2fa48454425800636ea1f9c2f9267d087e1788c2a82370ca410f401b8e02046c00d42bb8dfa4c02109c36b0e0a090a0d2c46b0919068e90c8ceb12e505ee132812d247d04661a98605266d0066109801907e6068c0cf8027084a0464a6782bb0bd603940bd4119869604620bdc1a3034a05ea1f9c3450dfe0aea109c019034606941098345299e17ac072876102f705ec2b3421387e6084a2b3c6c72875084e1098935049e23da109c0190346067c1f98663004e220410986870162257c10a90f70a1a0d2c3ef910d02322572109c7410aea159c0d1819f042608541a986068427067c0d1802711021d042f580e5034a023c109888512be1b1c3ac4741833e068c0138881299e08643a78353011e02c44af8c7d0ea2208c3a046638cc600623b0c3450575198e0d081210cc61b2498d475982f60caa3a2c3710655009e1a880268033006448c825911d51a5e29487c88b670dac91242bb8aea159c0d1819f057515be01991f523f105ee0bd88a289eb528473982271cd105ee18786ff0342067c0bd869709ea15bc44b8f6f03ba3d822b7c56f0ace1d640d087610a4307740f5904e82f70c3c2ba856702f616cc290934718f6182c35783cc8b6705ec37f81a1033e13d4359842523f905ee37f81a1033e203c35684f502f610942d981e903c63d4a0bdc521268e05ea37fc70b11464c8c12788ae8d2f15d42b3891084f30b3412e82788cff19a415c466386d21d122f6c7490bab1f7c66844f58ec60462278c2f32889124e22f872a891313fc88644298c22143c97943d18e9211c2148c5d51c6608141018e2c82f715d42b38355079a31ec305412984ba04a20a9cfb10c863e9a0a3c333268a4cf20a1c5290dd902e637f8cd880530cfc3e4401980320da445788a9048e228a012d39f0f01006600c8317070a00a400c86b3004a228a014c019062e0dfa012c1a1033e124c1e88d5e803f0bdc1bf40198346069400c83490656138c24480e4803306840cf8153052222a40128343068e0df401480190d62046400f817a803306840cf811902f6006400fc67f23f9006600f801901021a5c0cf879b07ee1e842f686630922050c3d24029852200941be933a804b22a414881530bd6159c00c81a3003e0694012832b070a13c4271816709ea162c05c80cb08520bdc34b86af005201fc93e92d48053067c3b681670d2e007c01482f10272051c2f6476d840634520a3c2031986051c6774697803200a40b081108523054c1bf832d06860d1c3d4892d122a0a441c388770ade159c0d081a5033e1c3c38286a7125224c4160891706c61a5c3ac876c8d2f14a4286869710521f7c37686330a7d0a460d0819f05211ea60a985f311bd05ee01480190222067c43988f3107e242c073817b0f43080c759417b90e6063441f415381ca44e40bd83470686054c1be879b82324cec33fc76d0cfe0954485467f8f36063433f88728f37095441f476d90ee24a40c688448ec306840cf8bc68cbf3f7c1008e4682a7054c45185750ace06840cf86091fbe077481041538342067c0a9880f1145054e1c385750ade159c30486ad0eb2006401481110cbe067c0a9884d04de09cc808465f833e197c0ac884c82f705ec3b085750ace06840ee86091ed11d860cf85750ace18247ae465f9dce3c1c1388ed282f723ac1a3832d10e624344c4890d0a1a15d42b3819f0cbe05ea3a2c1a3034a0d14a6794cb06551a1e3028353299d109662688d8823304642128019003e15e616c808085df0edc24642d988c248ca15dd4cf1676085208cc4250232006401487610576250c42782d90a1e4e444b1931b0c2e0bbc9ad81111102039c34342ef92be15d42b389190c1217cc7d942d9909e257c4a18567003200a42bc8677022e1d144ab42bb8f361db43b084250232159c00c80290af20444177867705761e8416c89448f431e8407587a581ce223a3d0cec50caa2332177c029084a00640888687084a0bbc41c46878a1e4e4498d876102323b2476186870f423afa343c761033e3acc287842503421acc35686a71d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c0519402886b0dcc24a82c4881b012ca2543ef86a2061a1eec6ad0d660e8c2de85c10b7616fc1f7901b207a40ec81f81e90c8e18ec31a8fc7206a40e43a08783089209b481583dd1c810fbe0f181dd20e241cc83a8fd90c7618d4323874120d641bc13687830892417472183dd8b1a11dc3c591af07b90fb61b8914a87ab4d1c9e587f927250f3e26b881e877b1c0c01543a38bae2a5a1b9c5d715c50b9630b90fe854b0a942508c1a857f0afc17289ab01da285a172c0e701d629da15fca65140603a45fe41b18c9e11a426e84ed085e3d2a04dc1eb0361006600c809a857b00643d041cf8032073a00dc019003501de00c80768263006409842a380320e8a14ec019079d0a6e00c849a80d30064034428f80321d7a055c01901550a1600c82e4846b006415f410b8032042a114c0190469087600c829c83db006414741e7803208720e4c01903d9071e00c81c8837700640e341b5803206ea069c01901a500b600c802c83430f8c0df419f8a2215142738c9f015e4dec24940199146095400c419b86e60b220bbc34d18f505d60918780818f199c9f8409b857a146c0e39114810b214ca7240558a3a0f32029c70924c900f60da82e28077018c02085a312f900e601c8faf0cda3e3c1f2803d00723ebc01d85ad1f360fbc3e1403b80a619b47c780391f5e160c01d86390c863ee47d286ff0fb619b47c780391f5e160c3f89173260a11cc3f791ff00a600f41f78f9b054634bc1428fbd1d8e3c540ad81e701ae1d947af403b8cda3e3c01c8faf006a38d401d875a80a700e47d7805500a6003404d8f6d00c602147dc80391f5e34fc6a1859f008252ec0e0897d18e608240f785cd1efe3e6c33182af087a370c1198e74813700e40f28fae810b00e47d78d3f1a8607940f581ef1eda3d7c7bf804118e64832029c0391f5e19b47c781e503d607bc7b68f5f1efe014c71a8f1b0c6a0fb473a4053807a00e47d78d3f1a8627d49068fb900a63e6c1f787c680a710dc0658fa4807b00f401c8faf00a63e6c2d6866d1f1e1e9424a87431d8d00f601c8faf007a01560f58f5e807b014c01e8f6d00723ebc336804103de3dfc1c481ab0f2e194c248862f0962311a029c7d5007b00e47d781e50cda3e3c01c8faf007a39d42c18cf90c5a1fbc87e403d8ade1da401cc03d1eda00e402a8f5e807328647cd928b033e014c01e8f6d0cda3e3c01c8ec71cba404c1148fbd092e12c42c684770336018406b87a7037645cc1ea4039834200e42dd8fb914323e6c029866d1f1e11e401e8f6d0b7239f478a80851efe0184071928b0e820d2c7de82930b1a098412f910122c1021650c8f9b008206ac1fc80c6807328647cd874104da4a2c0ff8053007a3db43368f8f1a7a35048e883f91f4a021472e83891d8e3ef431780391a1a1e643ce879f23fe1cb4400819b087214ac24c84351cea031471a840d013605dc0ba878910421d742a84085a3a2021450c8f9b2516067c029803d1eda19b47c78f7f0536125c258819b0f4e1eac8b9919f077a3b1c80980d71f7a06ec2c6847707ab0f7471a43bd88f230ba14dcf7f07f23e94029866d1f1e08a4763803902ae06847de8453250908a67bf803d1eda28647cd85b900a619b47c790131f7a11dc73d8d091e2902161fc8fa514323e6c02f84d280a719b47c783d307ae3ff47cd403d8cda3e3c0428ec70072170469f81991ebe00f471a80531cea08a473a8e351f4a19b47c7840d04023724396879d07c22dda114c3f91fee00341148f9b0dfe18d47dc42298cda3e3c1eb8f1a80a7018c2e083a51f72014c7d283f91fee1d5a029c437045100f606580c51cea018c7d2803d00a608a64b58f9a80a73c54029866d1f1e34fc0cc8f5f0b221704948829b010a3b1c1de83d50ca61cfa01ec03d0cda3e3c69f81991ebe17049488063010a3b1c1dc8f7f24ee3e6c1ea81e925850216042849724de34243294085810a1acc7e041a18d5a3f02042c1a100c600fc38c8085092a035c1fc83f1005a02fc7d284d31f35021603187190b824a441b68d3f03323d7c01f8f7f034219b47c7822905860994016855707a60fe41f88fa51f3610e473a80851c6a07a433d4557807e068403185c12522099401687191a7e06647af866d1f1e02fc2ab87af077a0f5c2588b7517fe06a45da47dba48e3e6a3adcf5f08921d6a3ebc5a51b111f5693a8f6c8f8f18f47d2466d8cda3ebc3ad87830f851ebe93a8f9a8eb718fc00647578c6a0032336d0b91f360fdc2cb87af25363ee22b7c0c91f490fb61d28fb880ab19b47cd80551f1e42e47d787c30cda3e6c02a8f8f217215ba02ac05507da3e9202ac0551cea19b47cd863b1f7247cc1f8876887db015473a866d1f360fb42b7c6ff1f5e18e47dc40558cda3e6c03280551f4a190c4b58fae80ab01540658e3480ab01542c8866d1f360774100875701061d6c2b7862d081a397c7d286ff1f711f0e3218fa48ebb190436a466d8eba19b47d247698c863eba3aec4391cea1d740628e348ebb10dc7dc86431f5e16ec0ee8641001a3f042ef86ad148a3ef43ad8e668cdb16e40ee80cb019238d473a8201006634b433687950ed2101c7c7875d19aa1f547d747af886e10f47d280c91ce91e96258865316e912a635c84a90d7d15fe22d9386894f16542c9848485570acc15580e083bf290468e8a3a839f) (ReplayFast.packedGroup 6 0x1de2348077119d0dce166837280ef130c2ab80d5118a4ecc04787d909fe106c05180768aaf14a427f86c307260e4445b8d1d102e20943c683090ef112a606a93b300e60a3a227c44f0a7d11a641d84c9098a233c28d852909fe1b0c1c9839108d20bfc184835f0f1a205c3698651118a23049f8916909522322234c51b0aae45a40478d01116e231419d84ff071a1de441487b310321f4436984691191155e29484ff0d860e4c1c885570f1e1e443c9878d10321f3418186d30ca2231446093f10322333446445579a0222dc4608191006115460c888c08a4710d44ad447f88ae11fa281c7dd0f7a0e3c1c88527087d106e1c683911156106c46444a9811e155a21ac4530a05107e1768434882b236c05cc523017217dc25c88c48173105405c841f12ca0e2c4ac4415883e1054473853325f1105620f899126a6263c36184a911221c1c2998165082a261c91984470a8e14444ba852b0aa112a620f84a888671c1c21944a98e1e10cc473441f883e148c25485f7118a233c4378cf30c8d148e20a88d48953105420f84a90a4614b497c8986895319b420f82fb119e1c3c36285f7290205941c98391118a2384254850d0ca21642336c4150bee23544628647898220ea2f0c70d18ed105620a841f8172230220ac38d0bee105420f84070e1e3e449d1804c89f31eec3a88cc6883f1c3c20f44d3a5f61434922441f882a14c42fb838d1f22151c9d1854b083e0ecc37c89750b423b2423d8fbe882b14c420a85150a8e1c3c29884150a2a151422385470bc202e44a9935b123617d4269870912c1134e1c683910a121ee43e944158172230429885e1082a084c4c1889f09f2134c4cf44f98bee1cbc4b844158a62178420a44d38a261c342a3441589a610542fb864689a713e42698546882b059418484151115191e30b852f0d8a0e3c1c883dd0f7e10fc228840889a702e4269870d1106142c4a944d389a6226c285897e8bc314c405c88c10a224eda2c8c78d281110e60e3802d0762123205cc0b90bee19b421c851526b64e442f086470e7e067e05a819e8873164421c473f8e7e260a21cc5e10a961c242fb88e708721cfc443443982ca0d7c3a1850d087119b633687570eb6144422f936111cd1d6e05c85f712ce260c299870325ce131c4ba47578bee1cfc46247438e7e25b2336c0b910b2117c28885f710aa4d84336473f88a2140a336c4510a0621a2323c2571239178605c844708be140c4c14591817214cc38183251191163600084f68a0714bc1c783910b2111fe1c683910cd910561c78391089a14bc2c68778817317dc1c68391118a115405c866d11c102e6323886f0172178446740b98c8e21bc1aa85152212038c0c3808f0bee231422a838d07260e4428184150f621ed441287c5284611fc47386510171191e20385f702da142c32381650e7e239c1af84398d8a0e4c1c8852f08711cbe2f8872e8e7f33f4470472f871a0e4422a85768c8f0e341c888c5119221bc22a84788bef17dc230862d11ce152c38488e1066a191c464872d9b0619eea3e88168c8f11842a5870911c218b447386c50bee0e4c1c884d70a46508c414864710de059428687168c8f17dc31688e7284620a440c84d709ce11842a5870911c24d6c05788ab23ca17cc323947a828f062c0a3466d866a14242f8937287470eb41d186511b0e548c2f588fd23c9191e28288ce8c5f11342f345f785b2230220dc7d30bee207c3db841a8c5b118441345bf8ca21b542f58d868b23508c2c6c6170f81160e4288959271e220a2b7c5150a89155e361838d07260e44284878d0f6217c420d4551871a0e4c1c885090f1a1ec49b444d78a22464a269c50d0a12222a24dc5f118d111e62f8857688d319449f844398f121cba0efc1df146110d612f890287bb0e441c98716879b0d0443a43a38a2e3b441e580e310424aa48e14373866a366492e42c58a260f32152d4db25c50a86079828e824314a458d401b86d60d2428e801a823b07dc046402f85420f7435686b30746175c2de85c10b7616fc017825904aa093c08e90251db2408c23d863b0c6a407481081210f061242090cc2717ae04845d9411d849e096415281e9093a0dcc1628ecb023a3f42162c741251601041a5808105260c648a5913b17910a9682a90271dba416431d8635049e07a423d9049001a0a947e9402f85421ab435983a30bae16f42e085bb005e093c0f181dd1dd2424484a8fe108f618ec31a9081001a0a9606487f7047e12445eb402f87ba017415086ad0d660e8c2eb85bd0b8216ec2df855f054a0774127849d06e600bc847863b20fe032421e8e92805f4a343d39173005e02040a28e7908e611ec23b92d51dbd00be017920305890dce02f8061047e12c45ec42c58082010c7eb42a583c60e8a08ec47b04e60472150c6b30bae16f42e082a108d20a9414f8434854b11a415083dd0d660e8c2eb85bd0b8216ec2df8495058a12c41b982a5038a3cbc24e863b08723ca2234c2a107ba1acc1d185d70b7a17042dd85bf03c64244127863b2102125421c849f1e610a861ee83a30bae16f42e085bb0b7e0a8482a863b049e412421c8495093e3c9a150c3dd0d660e8c2eb85bd0b8216ec2df8469092a0b141b982a1049e3c9431d849d08723c82234d023049e127431d901d0873125425880c9047e2f62088c02d0222)) (q (ReplayFast.packedGroup 6 0x157c0fe48378ad6176a41ac6e5239920c60f18f64905f48ec94d48158c92438c31c90e88c9318d431f90e485df05a48d1426ba59e086212dc66b05dd05be324825a82570da41a2923102de09ac8a49147253204aa135c36903e24f1c918801d04d520462628ac4901b137439a93310955201e10d859f04290bfe40294a305fd20165898b2715be200e293847e85ff14a46b78b8705fe2b943e48aec8aaf2b345658abb0aae2b0a051c1f30145200612e80e728e91d561a087548ffb115c0b947558eaa20a23fbcc1518260e7c60845838682160a3f8c04307f501be23384ab00de49ca3f7c35f06b62bba3f4c51d05091f960918d1c8fc74fc448393fe8fc32bd4568850714691466233851906a6199c38f91df05724ae23edc50109f629c23eac50109f628ea3d2c4af095604cc7ff4395872a12c2318d0e70c6243ba2fec5cf0bf902963d280a500591f460fa821a8e8b1b240f887448f9717c4a3d47c78a4e110a3e2c21b0432012c0ca478b8f162bd23e1ce3b04291f06a7992750e651efe3df8d508e6b137439a47bfa6ce44a22fec6030bfa034a3d2c7a500591eee1af80308f731a8435482928f6b065404647af8bae176406947a7a86a1554245468b8d161d0a3d2c195200d11b6236864e8f43008c23792de812f0cbc04b478982661e223cfc2650acd0b361668a0c8f3b131458c4799898a2bd23cbc4fb09fa2c2a3c9c4670a2e323a3c5c4c315e11e26097802c87df085410c859325910e3ea4b86f285a30d941c740a38146023426f83ee82530b440944771803a004c08b45e78c2e179a3b4c35326011d966a581c88ebf0724a47475d86660cbc533475b8dfa352c14e942f043a1a3ca47427388d609ca3abc4fd067d1d0e30085fb01a51cfe30d844284d74524135472f8ac61dc2023c0470d7d1c760f8834522c608542cf8d89286a124237cc5eb23691ba612e936e8d030bec37b466d89fe14fc8b687d28cb31d2465a46478a5e476230ec6cb239117dea118b208b93038401641cd86be2c82002c005039916fe1ae8ac68b23039c0748c068ab70fec2e48dd28ab3400437c881a8aa7143469b454f866a160a29dc61d0dd216d421f45238c56070c7dd44cf90324d3a23fc33b0f91106e1ad8ae8882b16fc36943e98e0a4d2a1eec34726690e4e1b587052751099e89b82150a9e099c1f1439186d62e121c7c61f08964c821c6c3cd0c6a536219fc4530c2e5362185c5f3067e0a6e229887484e703ec9fe40ff8e1a4d2a078c99919a102e617b94d680ef1c3c994400f851e03fa002c53b00ee1054280816507260e4447380f111aa1494002878f0f1a1b0c2ac88e0800b01dc00288c10666148c00788bd28720b4c452400f882a03c446a84bd118a14ec47386930172003a078c53b11ce14d4348853b11ce148c03b84150a020a6c309861b23a622c205cc077000a2304199853b11ce148c1c6838f0d860c2c47083790dfa0b2c6f28dcb07d21af2002c00511c2164420a82132902106a002c59104260012007c52300ee105428081650a4e0f72002c8d500ee1b0c2c884cf028a148c20a850102ca156c00780050726154c1c88525096e02e43c488210796194417d87050d7e1ae409f827308fe03c22c8c53b11cd160e29387c8899f133c4708077082a14040b286c30a4e148c1ee44cfa90214ec267841487670d4c63b83b3295a168432545598a461bf46a345518cde4fc229dc41500ee1404291839307224f8ca9d45238a4601dc20a818d031e14040b2839307222304473883b05f61b1429493e30f1220a44108d5d11620da437b8d5511561f3c470452380ee10540c6818f118220ec281c7052675134e133942c88d31a5435c44358d2a1a2c06940b980ee05941c9839109a501de05c807711b506261a880ad031110ae22e944080ef01dc437429b88a611a203bc07711c20a6c21584b50a0610d44ac84c510a1140e9a383550e164bfc28184c5124a2414123893a8a07212c4238247108112d68aa915100e60a821eec3dd092f114ca76429b91ce01dc21588e1092e106c37e8095272617141aa86fd012a08a42ef829a892f1bf49c9838d071e45546ed90a2885701dc21588e106aa0aeca40866723be25942f5938f10d2132425f819112e2265c9f889830a4e125a215c47300ee2384a40842b086a160a24bc38d072213f422b84b4885752042a884bf0992199ca40851b0a46119c245842b075a2312215c43512a6112c30b84fd08d10c161d6845d2a4610aa03bc077060a125a267c4cf098a12fc4c88213130d133e434885f042612dc4314497892e20ec26288ce892f125c41d84bf11aa084c4734497892e154441d449791ce133c24b84c91075133e41d84bf11a9125e680847309fe1b0c2ad8559092e1a4401c8681101a1f2c2678527116e2304886839307221f743f3878d0e4a0c2401844698a064432182c469060a233c209c4c314990c1623483050a7a14ec209447f8e3a200c32c446980ee11a447389d5118111a623f8305119e130c27f85270d860e341c9838f0722232446287d9116e347440b878d1a4e0fac6904305993e232203bc07708d2232427f852908960c122abc33b0d2d11a646a84bf015e106c9eb883a882713fc182c5f1071a0e4c1c884130f6e207c18286d48837235425b88ce80ef11a427f807723224f5c04780af0835) (q (ReplayFast.packedGroup 6 0x21f427e87df10320de49ec86fd082e0964450437982ba21f437685670fde103c1bc85d584b228aa1bcc7e70e4a1f7c3a483330eb2441c1bc80e305aa1c7c573440f8fce1c943f780310fbe2064445840f146620cc520440f8fce1c943ef8885081e0b5456745678dda028c0f8815d10fa0db42ea8353057a02ec06087c7039e184c2b3861d229609940e881b88bab1f9c39287df103214e4388888b0baa35242db868714611bb63ef87490fba2094051815d10fa13f457e841711061b1c34386d7a73a2b82343c2ed00d117563a484fd1a6e5344883808f062a079c56f8157081d105e3a48afb146a45c4441415d81460da40ae917f167e0c8c17b86af08ea105c2628a9b04aa2ac220bc347265e084c233851b2a4a0f44245808f073a115c44c84170f62209426480750db511f69ce8a9288eb07c445643d1868e5494914828e860302b4212415d842605740518301164e520444b430186d20c041918a40860314a41b4818d06021c2ca4288ff19a2063427e87dd0fbe20943a48d37273a2b3a180c18d19a202e43ef83d115b9057610986cf014614e40ae818d1486115c2f883010c1a11f43e9881702aa13240a78159104a102423a939d146511d6178910f1dce3cb403d9248860303941098a43068a02e4997889d146604ac121c36301761a1a0aec21302ba290c29487c9017222720aec2130d9e1b5c0ae8ab90a52115c44c83cc82bb084c36780b9048614a4451815d15bd090e1a291430ba9028e121821301450bfe4e3818d1471028e051830105fe2b0a180c0a316250bfe17f80a3138d0bfe05182ff031a28e4379882910320c049a3824b155d0c065888781155e50a423a40a381462b3405189bd04860bfc051818d145e0c048aa9347011e2a942fa86710f6220949ce948515790c0612180a305fe06345178acb0be20c045528781103e13143db8ac513365492180c2ff01460634517942910210b4644686ec81470c044e88301116e028c9a3810b849626ea051c301049626ec379882910320c0445b82ff048602b43d1942905a2273c4e480bb098634740518409137e01d408543018602093c5514301860222dc121934704961314a408ab0860314a417f88b704861bcc415877d049613140a7815906022adc5589499021e0cec553430186ca0d1c68280ad28524cbc26d87a316322b9c40694990cf20c0245bc2ff116b093ca8048b38f6e19c2458c9a1139e26fc9ca89c8915f2ae41238aa2915b0d1c056802728de1e8a2abc557297122ae8b787fe91130d1499748878cea124217fc88705fe090c1098b12910f0bfc561824310b21e5e3cb9481294520162298d6e8aaf520453e42ff8896201417f88870486084c4de8557021e2042402c2ff110e20122f6c5270bd920165658583145d0bfe12188ab068e4cbc109888709fa222417f810f02e6225a17fc2ff0c3e2012455c2430426221c27e910b09fa1f7c40c817311151f1e3ee87bd0f8d22a64de84c91581229e17b8658914b27442648b0891472c9ca358ade913b0d0444e488b9486126c5934227911608ac1138e88913f227c82148a19542126c515489f83c641e244ec33b1461226e2f885f513ed22662f885f5156d1d0e18c93ac837306d43a1821b043207d40ca81b901a5221e225888704862224a40889909fa05cc4084899a902222444bc4c51635224e1b289bc9123185c30d89fe911322243ee888f8a4e3342446c6171599222e82382251d45222641289bd12262742443c213048521ee38094629003116457f430582d251e20d0c5170609003e00b800e80b3167c0d0400580b2001215ac2b503b5192632086488f770ce440047658dfa1d92346c5270615026e2c2809a8aff0eb42bf42a986c60aa22dbc1910f75134e34684d287270d0c1c944258dee07c41b48315068a1092277c34109dd00162db80048553047c154431f8a1e0c7a375c1450dd501a61a5806886bb0d741af8acc90df0b5443d424388a6090a368c2db065e4762121c8870da2090c4378ac30eae2b32443c6d1157d22161a58749081e1d6488382cb05aa038c32c8aed26fa19bc58c46d184a21b4427e8af28da321bc12193db0a7e1f74412891315f9090e442824304a22b0a23ac4c51615090e442886f08ea090c2a78aca848726f437e8243061e0aec408447584a22212181c6c307fa14fc3ef88190f6617c46c1849b08fe19c49b886d1060628d4568808f0e2e36dc23a8af4910b220455f40958dfa0252441ca351a6e2b42440c24f152921fe4f48cc7134d21ee199943890ef03a45f9486f90de064412889bc90e72aac262942915e921be43e89c3157e131457a942910d521b64898341292d21ae1258aaa90d3149c3364867a18e43941ec90a890cb1aa496548638c2e2e1a32cc8190cb113c627881da856b317415a82b30961217ea83814890bb010c1dd4659a69e19623fec4fd0ff92166229817290af11640b94855875232fc10b4851830e4922427c5df0b76189a36dcb09192e1de22fdc6db0bf64b7a212c4250429213623388889097164ca21484989b64a02423c32101c206523e8d29f0fa10ca61948214908b41e40f2901c908718e47d1484183e602323e2c6d90f8920fe021803f09191f463e88628907b018403293488d17086c40386068c97192c34586b890770f5c0d9483983e20d149ab916283fb) (ReplayFast.packedGroup 6 0x508c4e84523866a360c40f87b70be21424299870325ce27242269371073e18b420444d99386273c4e38cfd0a264d6c38492ed0ed226840b2850b13a2272c4e483fd284614bc362948a88cb14b4232448384a2092c4f7446582ca4ba423284d8857f22543db881f18d1021e3808086824b097409241878a1e123a0a6c341090501ae03583c881f30d346b980f901ff0a3c0c34045939a053415f804501fe1c349a986ec808b3374008859b0c16177c3fc93530ec652043ab8045022a148c4fd8a21135a281450d861901da3b0a291c763290204541a4932703aa148c4f489a513d627cc2c880ed1d690116a408763255a3f7402287710af11d5e3869322857f0afc3964523849617d44d3852310fd1cb60c089c28a471d3428580930a450afe4e3814d0e120afa38bc63b1f5501ae03586868c9b42cc2508f38857f4d6c15f443183e20db43cf42bf8c9a1bb40a681f10a260d4c980876322ea19f42cd9319086204547648f91057e0e7c4e446ed8c5622447dd469d935228440768a008d0f171493a823e8c9b33f40a642d384a2093c4ed414d939a0b4c4e7814d0c1a19343878d7713e11936169814d0c1a273c3878dd68b2327b40e289d2829b271c3878b732696273c2f88fb7029a3eec31d86391f4e3ec423085578b26181c2b48ff68a471edc44a42d3939e27344e385230782270c19a8d8310461c944e0943905a626e22a7c6910779148e4e889cf1386271c19a872c88eb4e7c24d438394fe17cc52d4111897e04440518b0c810f0dac1c1808688330d1c97f43d586864ca21e8c11f15c10ab612b8aa484ef115c23a80f08223028c08884bf04b22a72088c0a302220c0405184bf055e13242628409162a01d41e8411186b6106425f82770222028c57b411187ba0442043c34706d6059c3648701272645448aa93231a320f5494f808710b60cac156864c88eb17d49864277814612fc13b441f8b22299c0758a8084ef149c13b44198726044213bc4fd19a21f7c3a4827682bb07dc0ae432386ba00c2088c111064504ae41286f282230444095440fa46a519408b439b8cd2107a184c4fd06110c8e0518322825704ac1adc0a3060312fc57b412b825612fc051835b158e0c041bccab304aa2a721adc24b15661314a148b1486030c0423a43098d8a0ff430b913f0ef210fc25183090e2d04ae051812b064712fc5904303a9022f82095c0a329de13f4095887d146a114c29f87dd0fbe20943de8749198e2bdc6578aab15c21bcc1818617157e2bec2078442825712fc05182af02564e6438585228257028c15794ef09fa33440958a3c855f063451e42818d1a2aca13bca3d1a6e2b620f3c69d146504ae3ef87491a6e331c5598345163e229c56c40a38096271c02582770146095c55740a3814604ac0f3879b0f0a188419841e7814604ac13b81e700964d1c0f880ad06a2086c2f585390e220a04191835b16210a060f880ad06a2086c19885df004e000c0b3836d0d32449c195914b0dda0a0415786b886b706446b082df05aa2d6a191c35b15c90bfea9e8470825709dc051804b03ce0bfc51c853907361404589879b162204ac57291e1106504ae29c839b16261e6c588812b0d1a2aba095c5010a720e6c58986c90d0e54f409542ff809628e413b85390096079c1cd8501067d09de0f3804b15e5079e0f380a306d2012c13b41e783ce012c17f41e78096079c4e3431d8e164c1a0f3c04b04262c4c05183690096079c13bcb3f05ee11d454c8255155d079e2ab804b08a6443430b87df170e1d24572910f025728e469b8ad4822313f40c8833e8097044409589c30146012c0f3887d0f0a1e6c31083310301079e088804b0256270c051879b0a9e273a025c1110256270c051804b03ce21f4121d3470301079e088812b13861d5c4e8404b938627444e7804b0303095c4dd404b93860cd429484fd0f961f2440b887d104a02b41a88d05063a060426d867900962032095c21301460da4191811108ae273c2f8812b137609544dc412b814603944e789d1068a02e499789bf138204ac19d824282bb0db4909411182ba079c0ae811106f2028c3f3872508321e143cd844b0c420cc4293827686630d4405691370662181a20cc19109fa096419f8aa286630d440f880ad100d009e0f8802684ef064413b82d510660cc4a1c4277955219b4576415d82220de40b3815d01462b843be888f04ee1b2429a87850d2218842628af50a361b7c03787a1027109de57e84c502b2055457a810f28522b4455585f5066e097422b84fd07fa4e7441487750f6609dc10084188efb04440ae8ae106f2028c3ee87df104a20643be879b15f61e04439477da73a2bf2088c77d0222079e0c8888e82230574051837900962aac12a8a9480970db40b3835103e202b40f3802704ce0604001804b01820bbc088477d86f213f43ef88190efa1f2c12c8aa1268e095c546477d8fbe20643d9837902ce0574051877d15f64d1c8aa8aab011e4e5a3bec7d31b062aac19d81e715a1043608680fb0eb302fc060802c84cf0db40b3835103e202b4133841c8ddb0d440f880ad1976009c2f6d355226d105e1cf9370881f02ec15e437982ba21f41bc840f111e13f43ef874910321f2c20b856784ae28b220bc759220e331c0718ab10e3e2ada207c5ed29790de60ae837910fa223a1bcc0a302ba)))) (q (q (ReplayFast.packedGroup 6 0x43c2788727049e2a62116c2f50e1619a411683348e4f1f6417a82130f2616c43aa80b1237601fc2f584090ee21c9c6348797902e093c41286f315451dc62618b188eab16c4109861b0f261d544578365028620a440c807f0f021dc23aac24b156d1c9e2618a3a89e3084c278879710b22c4a301c07908a913c625487930b62084c315861b0eaa0bd47bd8343041602c48dd87270c0610d427880391ed6078c14f8a928eab1f543e3861b115e0d940a1882910321f2c3aa8c690be62ac23e5c24b14591f1e42c8b26821f1bd408784748f67038c2e4410f8146460445a8213014616c408788590f43028c4e888a5098a154458d410f89f6043c3af479f939e0634520479b8d1a273a3c7c68d221a22ac58c477d8f022a823bacc9b00fe31223b8cab109862ab23b4c9bb0ecb1314558475f89fe1404520475b83e61d5e99c80cc8e8704444e546f588ea094437a471f945a1e045204701934226ec3e789ce89f713fc27d8b188df313144e846f5910211d2377c0f505290ade29a86910dbe154423385c900de12ac8ca91a5056d1bb62098af48cb30944435447595760cf619e82d10dda19643778393159a222455e8ca3145e0be437a847515851bd605891bb0bd64e7c63446ef83462b1426187008ddb2b2c4388659957e063c5178c9b09521bbc56242d1867a1bb437a8acd0a521c7c37c834305f2328c4448a2f157a19641b1882905a11c7e4388aca8df31be45528acd0a52192c380c07f15811be65658aa5159a25e42d88529145e03c456146f587261bb2377c4b7158d00be01786ba89df0cfc566433d89de2aea010c33d00421722277c6ed137a044427781770dc513be08885b1159613fc8c08a2f098a2b1428b910d098a2b143ef84ef097e2b1a376cabf04b22a3a371c18d145d1b760bb8e3c8d6f095c4f4468788ba1052332ce77101d195e63e8c69011e1be2325c4590ed5188e28088588c43187c402461d89f60cfa30ac5012a7917ee22e83a28b9319bc9e945498a3a4c1a0f6c5350f0a1a440f685488873145c21c456d8262177c055443180f205842e4427b9a3a1954076827a885b4b3494d42b9825a51920d0c3ad0342479214cc63d1eed06861ff842d27f60682033c067237e0a62103d0ed1d0a19da00ac01518d9062603d80750059041608282070efe041410386050a3a31dc15c864b028a188ca6e86150862041410382b918ee192c31186af06a602c430291370a3a2f9430a862b29ba18740c4856d02ae3b0a218d3470229081e103843126121c2c10344f38d8e0af489380c1039d10c621893991592093c54f443195f20b1c32581050c420f242188c230bf60b5432b8c05181e29a40c5850b10de051c279878f1812038c412871f1819195e3258621020a0b1c1e48431184619922fdcc230bf510c608281f106a60af405f80c1039e10c40da802d008208522fdcbed14da195c60f408b89ee17ec0454665961e195c51f42c7858e2be22b6c145022a15b475b949114d1195e28587148c970414325867f0162181415c86650cae19ce10c865d80f2070232bc1050c9631dc3858a1504b22792325c04510e2081a153c25d0dde48ac153462f8abe451c6f44623820a21ec1034621a68e041230ecc7b1c2917fe34391988bbf099407b935e8adb04545418eb6866b0bdc1a483348a57058c07b810700e600b40fb852a866b19a42b687430cad041655a8335273204122d8c51d06390cd619a8af88b3719cc9f8459185da507a2c7c2e301ea0a4a2bcc6fd0dc60aec333945906220c3c8eb85f90392034c37a85bb0d6915269f887a484530dc437e86e30a9208a41888579043a163c06945798dfa19748eb45498ad2188c3af452b81ee071c055900689a717fc3f444cf8632121619082630b6111a697480ed286110ce31592ee845b0d4c219420788ca2be20dbc35303e2085c89b83710d923f6c0db82070c46188411684e305090b9637e82e488cb096454f445580e600b2219c4690c950f261b886fd07910fb61b881f106a60af406081cf086218740dc81d10c460fb2151c4b10e6a0a8c8ba410584962b2207ac0f5020a00b21e4c75b09b64f3c36e86210ec90cd612b8ab485cb4e94349873d05e6139426d86230c42134c06986650d6e1212163c25904a22d12092c4cf1051011602289c680d7038c9894045824a2734022833505ca4d6c163870f269601aa172c531058e0b941b4870f25f223fc20c852a85cb0b1c30686e70c561c3c17242c78a261c349764125808a0cd410989d0808b0cd44e682c7008a1c3c444934b024901ae03589fb049e277a092c70f070e0b2c9878617079226f44e089bf024a26e21e4c9fd049e278a035c9cf134221b44de4045858e0cd44e6806b00890b9644d82e480d70b6420489c70e1e0b641e4860d113610cc03589cb077e436a219c89b0dce18ac17243c985b21b9c3ab8cdd29021d8c31587f91fee52b41e4861708aa219c21989bb0d8a26844e589c908ca26fa219c0cb25590b1e19a89cd058e2dcc4e842c7866a273402282d9081215e450e8a2113e20efc9a985330a9210cc1c9860d143e4be416389ad140a04542f98a1b01da3be22bcc9d126a614cc219839325f214aa296d2c10fa514ae45889ba866b273402283350e59148e1fe86170c5d136629593d4866b270c26c89c7066a360c40b88250a46) (ReplayFast.packedGroup 6 0x11521c6c61b11190cf62618af4861704b42ef427795be1bcc23a4253897a2932114c4b71475074612081d1023506f613b81bd146a2aac280833d04522bcc27c8252845308a455f862307362bf2114c38d0a4e0c2c1148afa871b07dc57e93db0a02114c185910d0c2e2e1c57d87dd15c220941c6913e8763092c55f433d84ee0cf4555439b8a4e0c2c2bc8afa871b19e424b8667020d0b960b5838c85a34434233855084ef0ab4269802f04ee12a41688257155e0b944018ab685cb443419f87e715721c9404b82e5155109de0de84d304ed07b623381ec84ef159c12b850103ee09dc886439995a612f456c42d18a0213f451c42778fce1c943ef802f154e28b404b833f15522ae440c87490a2e15e43498ab7092e05341d8865684a72aac579809304ed06f612981bd005e1f6ca9e87e0837b1524168802f073614e41cc853d098610240de94af012617d497488b30e9915261298a3489ef095c52e425389ee15243ea856704a644322a4c02f09510ab632c82ac89ef14e412b8398837b11740de42538fbe1d242838ab104a62a6a0dec39b0a720e640de93f7296d134e12c94b68953095c553439b87362b4224bc2f329260db415c802c8737063c518438d8a2e13dc20084388283040c28d8141091a19aca7342b79e86127c8654107820e0ec42484101831e025a02ac749092d00be02a8101014604440bc802f0a7238f468082b6820300bc02a853902f21b7202ac38d2766029c04e8101069a0be402a438d805e05e429c8399067b0954a5b42d19476063c57a417984da05e405c835a845b07dc0c441a382220e320bcc1a304da4ebc116833d049605e2017c39b04da00bc12582d0873709b4017822d0052068c0bcc4b7156100be01481a3005d05765168cf3155500be014802f279a12a40ae868d0ee9057655880f1896e2aca02ac07305c6504a017c055005e19fc55c402f80aa2ac43ea817900520be40ae8aa9096e130c559802f155e115c431405580aa0e6c12b8a3480ab095c01482f902f203c42d8805529d103c60bc865b07364f6c0788af2873705e4a12802880ab16c402a878a82bb0be41a786c702ba0e6a02ac6610cd20d3c26980550bf210d43d786ba805f1984334834f0a92134c02a85f901a610d4017467f82f2196e1b880290dfa0be4334892104521e4c26d920b0d0505e6542865b15622adc516910d0fbe0d043a48819250605e232dc0290d1a4ebc12b8afa8c3b4e7455c45c9879653e4516459b90a61f649554551829a1f7a0aec25f1e9e03d40b5815c805300a401089c309e309644dc444f880e1d0a014c26d017213c2010c02104da13c4088802901831b241b88fdb069602c406083150e8903061a581f1016207dc2c1821b100e030401640298222008433f826d09e202e429c87111a8a12fc13684f1004202e4088867f069607c4058821b0bd6113c2398d0100521fbc12c8aa1293a2a4a014d3db15f600a451a84590799113e2278259098a2a6a227c26d09e202e43cc438d8fa6274496089c0866b272c25e89c4856f272425b89ca80532bd4578855115ed008601082b70e86149408889c7139e00a44dd4301938e268407889ba856f00843cd82b71a020c04346876886030adc0108d010f390ade010879b056e149c2cd8021089d0ade2e483010f420adc346876486030c0419a856714690cd629485c900421d7c180833510421e04555845307190cd639187cd25f61ecc19a45c980421d7c5208ab70b921e8415b878e8b9300841808afb0ebe0cfa180c02107261e6c010830129de113c2cdc59b097e2aca2cdc76b0c96111c26284bf162a28f41d18b02889f12fc58f430180421d7c3d08529060228b455b84c5156219bc28b93f108ce053455687df089d0c0629480210602172407184530ebe14fc3b587df14821d24a6f43018ebe1e3c3468a40804309b4278865b0042044439640218b621cb42d893bf004234043cc82571572187455840218b62008418084bf0b23095c55940218a4e14742c885b100420cd42cd84530a7e13242808a36866b1f5488640218fce1c940108aa9155621bc51640218fbe1d2412b8a35066a140401047d3938e273c3e989ba8e87028c3a141f783ee02fc20080a10119121622e91e48183030424247d98b9612c23e5d291047d134e2af856109a51f1e88286248efb1df4546479b8f3626ea23ec47d154514862908bc68f2f140427e89ac8f271bf46454755a98e3832380c61718791a7e0f58f9e8b0707c41a5927886b708b423a84f10d3e0d6c1c989d105ee495441488190b06268438089c70936273c393c70b070d1c064d082f70b62273c3808c69016217ac8dd469f86b6160c43e435b916a0d6c8c0811086b7064429c86dd06b5158e2b1855f0d3d13c623a822d09e21c9c1c987930b06101c3aa89cf13a226843fe8173138e111c22c83a313891e4ea4084068eab13fc28089b48e4f12fc11646f58f022ac22c1cd01080d13c61168475097e0b4a203c4b713910cd657a87ff14690abe15789ca845b012c23a824f1539043e1258ab280971bd423a810f066a101c02582f506860dfc1b584a909e208b43cb849a845b0d0c203804b05ea0dfc18c822d07e61dc452644f1849e28aa19ac6f5021e11d419a822d04261ff45218583164d08b6203822d00950cd608784070952012a087c6f508ea)) (q (ReplayFast.packedGroup 6 0x13b426f825b29c102561a583f2809303dc03f8af1067a03dc0128049025e01fc57881f102322bec0258501012a20a425e8af703da1f0436b8afc812b0d0405881f10e9220641e58c690ca217ac0838219009e0252097c04901ee149c229804b0a02059429c8af307fa04bc57d86c30be2126c40b881f0f7a1e343db8671011e0b9405d84430882184c30b849915fa1e1457b412f81ee04bc0ae8af4825f03dc012807f15e2146420940f7809203dc097802503e2046408085270096063c012850108a614fc3ef9143069604d45278ad6826b012c0c794690267096454d412f804a07c408c81010096063c28084531712145c05887491032450c87b814d041e013c32b40f78096012407b812f0666063c2808527221a1f7c52787c9161504be0c785012a76063c01287491032450c87b91070796083410780e30ca2013c24840f780fe03da080c259154103de02580f702021dc45834101804a012c0c7850108a60f24293853f0fbe1d2488387dd104a0404076839b09861b6a080c33f163503de229818f004a07c4280810101ee149c07193de82030cfc59381010d2214d43c284670f49040658384bd163d03de1a9866710aa124204ac4912a46038c07b817d0eb2023c0468454809305cc080809500920cf40998412812b05cc0808527157e012c29c8af3012a2bec24d85f1102e207c3de87b708961cfa04ac1730202114c012853906a61bf415d8d4b15ea04d425b8af70d2202541e390ed05460dcc09781b8826b2bd4579846315e20ecca2341018a4e094401282e70162012c0c7850108ea114c29f87df0fce1d2439291070a0e04040718ac5157a10ac09a84bd15810b9e293804b031e0094128850108ea114c561853f08fe1f7c565874906a6141c15d8ac482e7012c280816d0a7211f42298abf15fa05cc12782e688fb012c280818f04a213ba225c6710176023c172443990ae2b4a209c4bd15ed0ec62258800873713cc1c7c259152104d6563813515890bae175806880970e6c012804b016b328c17d8b3f063622b2025c4130762012c136839b0a0602d45208a43113a0e3a209c04b04da0ec4012839b05f6140c05a8a410ebe28e4521889d01621bcc8dd91a1105102d62098a2e809700941cd834505f60dfc18c84131462012c1f980b488270094340839a876321c41cdc39b035e00921cdc5d5146906de364837106ea3f6c0db87590bd6180426780e522490b9647180cc82671b2429a84670dbe04bc09982e508710dce2eb837284f70ce413d41d386da074a1ccd501153d0e56282937686eb02a42c1435b82221e5a150c345041500860a28020845309b41ad4111828a04420cfc52f0a7505d622f819e82bb130c024c07f15e10096024802502ea057411482a10c1a2adc55785f10e0a3eda012c02f02ea01240128cf302ba08a41508aa7145a2adc5578ab906721a5a150c07f02ba08a4204804902ea14e422984630542183455788990e0a43ba150c1750a4e05741148049004a33cc0178aa7145a2adc5578ab90672360c44c83fd0c2e205c2bb87bd07ae10fa0aec17502ba01240128cf329022adc17d85010a2e0dd4559821304f22ae4554939d105220642e48651020e445407b82a1154a093c546437582ea12f403f8aac82bb05d4024802506ea0572150c1f70eb21e24295425381924a520bac07f04a605d4024802f04261c1473b83991ec20a840d484bd1539094e0248175004a520403f825529e22a843258a9682eb05d4281804882eb08a412a877d102e20940ba8253153905d613c847c804b00940ba8ab0830b0c4c97e4175804a01240178aa705f605d455b8d1d096e205c559882504f2084c30e8aa882eb0d2438593271a3248745468aa915724d94552412182ea2b4a012c07f009200944ea9181068e0bec90e8229072a0e6c19b8121030a2c2c58d949915890e6e1258474872b130c2048aff16121ff4560422990e20122012c22900920e6c0128b190dea205c412821304f22c6c9ce8ae6804b0e6c1ca802487370e6c12a8a9a873700942618049069200bc38590d900fe0a862049487152d08a60128229072a2c5425e82a0872b130c150c07f02e908a602482fb005e0d24385932721b201fca7181a91ec23f8c20482cf097a2ba205ac22914790096024802f15ae12dc56c821304f22b7c05a8acf004a2b7213cc73329e601fc93a41bd85f648720c2c24b159502d61a482fb243a02d20baca37160e2c042049468816b11d41238a90809309e45558175054209e4024845710d22bea024c1bd016a061402482790dd9061613c82a102ea06f41cd8af70a4a0ec40c2832d0f920e521d8c52502ea09e415084570cda30ea1cdc27904a609545b4439584aa2db21b9c695078a0e52150c279016a2bca13cc25704b22a32024c1031aa21d9c024807f0f7d05d625a81bc81e30a848a840b5837a03c463d8313121203cc05a80af15560e6c3ac83b081e309e40de8c7b061e0c449e58c9f005e13ec0ba8aa7156e2ac432a837315521cc40784175837a327c9e584fb04f231ec189890901e602d4057841302ea094456544138eb20e6a13cc1bd18f60c3c188890901c64f2c64f802f08262a9c55b8ab10caa347440e84b70eee2acc13c87311551104e0de8c7b0626242407980b5015e0e6c0de8c9f016a242407987590826092c562439ba00e) (q (ReplayFast.packedGroup 6 0x2bf2095c08702560d7c09a8529009600a400d820d09aa13fc504832f08a6179c12b8617017627dc8ec826705990836095833f010d04ae1078222810f012c00c89d080df17ac14d405580aa11c2017c0c714dd006e00c804b012e006c23a89bd005e28bc23887490f220c8c2628abf158a22a4a4085fb159500be00c801b159a14a402589bd08ea083c55f832f05b6476400c838c8037012c1148097003600bc043820d025613fc0378a31097e2b643f184388257021c025822900de2b74a40824280df0834017801b0a52096c037812a84b70834043825b29021d7a12dc01b06ca00641c68804825704ac51a420d841e012c114820d04870944568420d810e00bc00d852900de083c04b84c9004e2bc2043c02f0036012c114808704860834095c47102561d1a121c4c51475021e017801b009608a4043820d898a2b5a043c20f0a52131457a806f8c3e1b42017c01b06ca012c01789a10a021882017c04b041e0b4a00dc04b012e00644e8802f1636006c593806f148612fc59087e3114901be00c802f1636012c04b8049804e229200dc019005e2c6c025804914861404a40801a80930064107825115f900be02580190df1009e0578086803708a400c89d115be2bf41ae8714803300bc00c801b0a72012c36e80968033012c00c8027032226fa017c02f00360124014402f80320e3c013c01900362b4200cc027028a006400d85391c7a009c01780318c2a11c2017c02f00321752017c01b003228d2013c027009613c2013c01b044500660378019004b064404b80b704ae009200cc06f005e090c04b826d041a006412d8031004e0a02018c52709fe16fc39b803084b712fc017420d848600bc26280970a3e34143468ab0804f02bc1a88cbb0bda009a017c2430d9e00bc106424380de025c28f81351a0a095c55b406f812e090c12d80198d2214d40b386c908ce46cc25583ff080201bc00c81bb0b8a1bec39c425b80361e64111424380362bdc00d84bf0447012c4e141ed816e0442043c485080209cc0c4402f816e025a00dc01b07d20e4401780972302012c10981ed021e088c043802f0d1a2e72043c097009607b48c0802f021e12fc043422383da00bc56e41ed812e4604025853903da0e5c12a839883db08340f684ff0446443404b91810fbe206438f422389fe0bfa0f6c0972302096c520410f937e06345184087805e282434689ea804b00944dd401b83da021c02580970452006c29a8277137d021e111811103da006c29a810f010e12fc51e4223821e07b402580871341043e280824303da5204109804b012e1dfc203810e83db07b40a282290446084c13bc4bf15b1088e0f681112302088c13b8213147909de13b81ed08e21d243ef818d091109de11181ed0222460412d82131511096e2808243831a0bfa111c4bf03db07b44de81ed049e26e20f6d35103d9068622e81a083db0834107802503d9083e8c0809683db0e5c12581ec841b00943cd4183a4964abc0c1410f821e0c0c26289fc83730974167915a83530cdc0d481b883db1b8c4de41bd862252d20dcc25d059e11a20d1c69d10ee03ae07380eb14e1060652b8a630352292a0bccb9f16ae06a45f3417387fa13643d88416828305049eb416f816218141a9913682bb486c245414d812e012c29c8e3d1462042c1144135a796025a085c1790162109204bc04b014604440858029012e271c4e589bf0a4a04d423f89cf029a274404383c9060105360258111138e042c05189cb0a4a33443ef87dd0f7a209422b8308826b012c08880a3139614940858029137e271c04b89bd026a1ff423f89d1010e273a09ac04b0222028c4e58525138e042c01489bf012e2684668847f0fbe273c3a485072902272204bc04b021600a40518111012e271c4e589c3137e149423f8243139d025e025810b0052028c088835b138e272c4e189bf0a4a09444de830108fe33444e787e70e4a025c4e083ed067e274208cc04b10f9042e0258111089e042c09a814d28520d1c20c8705009604440518118829b012c088810b026a271c4d0814d0722273c1a085f11b06207c38287b7269619c404989ba829b012c09a81111342028c4e589c713a252044e783411b06205c4128caf138222244dd814384aa540209ac04b022214e471e89c328520602085c04b0146044404a89c7139626f429281352902273c085833b293226841ee89d082170ce4a4c89d10e0a518c08541358096044429c8e3d138650a415641199396520499781a2812b08a44df404b804a01241a282fb06fe0c6c08c80b1043617ac03f88710a0606f4025809516122b0458385292a7e357204ac04b004a01241a282fb06fe0c6c08c80b1043617ac4388503037a02543b88c69102e20941ac838d0986050c58d4095804a01241a282fb06fe0c6c08c80b1043617ac1ac831910e2140c0de82a100960254229852702ca04d41a08c69102e207c41287fb04ee1ef441286c3071a050c5668aef0c8a09741ef87870446111209ac165164e2bb45658add0d8a14a412e8d5d0c320ce4414882d061a1c843fd82230c8a0f7c222412f82c601cc0e34119823200940248503068a06f4315838d00fe14e41d884631f45046602480250a060d140de838d0c560bec1bf831b00fe14e41d8840908c6215485483e507ae439450c90c6820f05bc41b867681ef) (ReplayFast.packedGroup 6 0x6455a413580322c745929255159104ae08081108243006451f411980321de4592411180321192080c10127221c0c67e85110a1e152c230911d023204845858b1102560444204412ba8d23e7460183bf17f5048608c81010e064e442878cfd0a961184223813307fa048458384b9163d04862f887a90241046608093910a1e1c0c2a58461147a28dc25c8a3a822312e4586410184ae01ae2ea806b1642040428987090a96117c2a384e508c204640888409162a2c34559839f0c2e0ecc0a1862b217d044608085130e12152c22f854709ca118408c8111173a2ef4a11936d0a0d044628987090a96117c2a384e508c2046488e83b3028604aa080cab302022c7c2fb8b0d1b5e20a2080c0b10bee124c2f5810080d7175403585130e12152c230911d022204d455c814386a607c40919174826b18ac09a8f9d1f760efc0d941358c5610241c683bf21bd04ae3158f9d1f7620ec7c841118a261c242a5845f0a8e1394230811902222ac425c8aac8223111c1a991750bd6094408881f10247032ca2941118d8a10cc2048ac302222b12035c06b04b22a8a035c5d50666048c288845f0a8a13940958ab7154e1434a1188290e9220642e48c691a3a19442f58ab124fa01ac395412b86be02c424985eb0ef20406414881918d20402091c67b0246096454c41239b4a040208cc667257a5162088c1650a1605ca087c51112d1042e1b6841c818f0eb46df86d90915028e2fa8af2812f00645824095a6ae46ea043d27d09221394211854480df2264579405580322d845c8852d16fd012e00c8a9e80931c2414e403180322c92017c01915b500a62f985f11771009e2f985f11749009600c8b2280430064564401b95f2006600d8019031e064402589a10036009400cc01b009600840b680550096006c010818d003200a403789bf012e009c058834503e21bdc9a582150596069c357827b0e3a272200cc01b009600840b6802f055e06344de8019012a08a404b80270de620a440c8c69079634743e785eb0ca227241cb951508ce145ca1a848a805f006c010818d009626f400c8097004e0d0428084b713921bcc25e88290812206434340298096006c010816d10f9006600c804b0036540c01040278042012c0b68027003614e471e93990f3d009e010804b012e006c0c6816d0a7238f43cf802f1379008600d8021009600a401380310092043c037c10b012d0126018809704da012400d805582860e5a024c0b1068a07c4a2982668063006c0a6833b0036268408882290d9e1b8c01882af0032290c29484ff0d9e3574414881903be1b4c36a871f0a2e119c32885eb0162123ca8e95150fae46ea018c019148614a40f388891aba450438f4027804e00a6107801b012e02dc1118aab02ee2b4463d832d041a00843c08817103a20943bb84bf15ee13143bc84c902b22bd418382430811008600d80210052012c3cf4029804200a49cc804b012e006c29c8a2f005f1dfc1cb8247073100a601080278232006a010c20f0269006e00d804b0051006e0108097004e006c018802f0a52012402a8add098a2b5c03783cd088e11641d18ad280df17ac2f98267154d0156013802f0062008428084530c2e2e1ca428ace8093012c01389be8063009c010806f0a020cfc568402f804e01ba010c027004228c2013c02f0062009a017c027005e140404b80490a2e17ec168804b06690126013802f28d2012c00c8a270a52140404b801b08a61a3419f83cd13e6031c508402f804e00bc28082ff0096273a013c02f00aa13242628049067613fc04b80210036009c04385290146114c346833f10ea29640638a6e810f13fc04b80210032021c53d402780920cec27f80970042006c013852908a61a3419f887514ba29c4063c5eb04cd015601780490032008402589b70a520cec27f80970036015405189ab08b2192c43a89a50bd6099c19f89a881470cec27f8097010f1174091841480ab13fc02580210fca26ba017c021003600bc1b483490096025c0b7851d0e165204a4283810cfa436408a82cb0d62194402a84c5010e11c4073874b1dae3c143bb81eb0f762d72043ca5104aa297202ac021010e015412a89e129062762043c9a304aa269202ac9ed13a606e44f9402f80aa00bc280833f010d01560178501010e14a402a8222805f008400d804b012e05bc05180c70cce00bc09584c903da4fc451b41ed8042025c00d816f04e500be0178a72818f006c04b816f0096008406381ed098a13da0f6c04b004204aa063c539005e14da051c4bf03d900be05189a9098a13240178a70810f031c28082ff010d031e01080190096530c4db8111097e132454580c714f509ce12b8a5e84cf02c48b141ed8042012c4d0412b84ae2692024c0211481009e0108019150e131402589b6804307b40138049025600842544027841e012409580210222009c1078049025600842628bf2804f13240138bee80df006456f404980de04ac13980190256044413381450091099e095826700de09cea3f85b684cf04ac00c889680df083c0374243a7fe51dc9f841ed83da04aa037c1350676090c09586cf0a52044426480af04ce01bc0d0868d174501be0958111015e006c037825a84cf04d419d82430a520a6c2f5812b026a1314088801b0be602bc5d3825b86a244da09ac13515f5090e107820d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc3208f9e84071c5c7cf41f38c76190c84341b390260b141db41ad89da11bc420802c83570104032911d0a6206ac1a5808127020354016870903e506ae96e855f2891069e3878026807b041438882c7007a02a2083c3bf008d03ae227873d043e3a041b740e9828a03aa060c0c11c72080c72a40c1840208147fa40978ac637d203bc39f008f03a42048047012e069c03b8a37138a0304583855325f632c456980e316021c3c1d840c1812e144c060831d15a503060238077146e141ca408b00808f069c4e2810715a6025c06081ab05ee1c3c02341ab8cde4d62060c1070182025c38781ad06860bdc0d58ae30d32097c35e82e9298e44420d6c10715a506ae10981ab0e8d030604b870f034e2ffc1a182f726522dd462580c0820f069c4e281ad012e1c3c083875110461d1c3bd882500ee28dc5838b0303662c2415492550f9e2b8c5608aad05e21d820d9c097020e2c0c25d838b160106b608381a729024d744e24107812e1c3c0838ae3012e01dc51b83390ea2208c3a58777034e06b402287bb0ca2004457f8d83160d06ae41281aa835b54dc04b41aba73a2c22083c09704da0bc434c86bd0d7216549d19485020d011e02386b8834f4cec387809680ef03a48c0809700ee1c3c074415388ce4bc2074d32515e101de2be81530a2a4c942bd80e9008a01dc578415388124d6c3068fb7087217c42f98bb080ef10241a392ff00ee18ac0d9813d18963c4a08cc5330e0e0c92074c70901d24554065854a81d30fa49c48af081830f54571813d281902d62738546814b029416f82dd0605029614082db0559006600c82ff061203b41974019803203a413940858e12199ca2c831f2a1e06b42a54017816a02941dc82b300da057c3fa83f527861b942af80c1010a136c2989259232a06ac210801705ee329c1dd873b1c7a04643578152823304149174017820a15a42af82fd002e217424786af0c0e0f7200bc105002e0b241c740c1856601b40af80df027102d605285350566069c15a40a58566057c09e4095812a4ebc1508073236e01fc03c913b06d60c6c18c82f526760d1431580b501960324231821b200e029407a80d50526098c3dc911d0d5a17f205ac09522760bd41b5807f275e0d6c31582a100e646dc05a8119208e078c02540b588a2025a04ac2fb227a0c6c1a2921d0542041405a807300f201fc8db8095011e02c406581b7042e155c40780c0836f1d04a2881c11d0a0e3a060c22904f60afc111403d86ea1b241b88fdb0eb207c40db80c1069607cc98f81cf00790906187824081df01fc96e80ee834f069c348883487071c3c1c14459875a043a1b2c07306c9115e88b9198870b0edc1da85a1063d0e0e1b483850626113c129854a84eb17d41c1422d831a09d200bc22d0162005c41c417d8a260412073c17d01ce00ba22ac64110c1113e178844e88a71594040444f8dee3564225c04b04aa050a222c46d04d204ea220c4412a222e02220c5f30be22cc20d1c1a303d207bc80441a3a10a07ac7ef40eb834603ac5314439988a17d45db443388663bb41f28ef688670f7c1eb8ef087bb0f7431886330c6e43e2218c1571ee50c1e95a854681d303a418342bf8a120afa1e7c3cf18d110ae2f2842e884b041401244238c5a50dc1de44199f5628647cc410f88be043a20bca3903162bca0efc1df089a28e220ac407071a104e78981511ef5101e1c6840382b2053c79744018be22bca0b8c4dd02e10fce9bc849287db0fb486984a11e790fb624e849f1e910afe2f882be858b168416243e98a261d8c2bd812a87bb43fc87d863d21e10f3630b861b17a50f2e26f91b087931cd492643c78a22509c9c0419b825a066a0f9c1f3013e0234201868a876701cc03c80cb01921ed430143b18cde0c7a166c709260101de1a38076815302a412c82550599007e1a1801e8747435c31f90ce87371ab4a6d4397aa6a01121b1c10505a10cae0148bbe8593157c9f34267a3361f1a12bc899155e17cc5884055855e015414e41198dee18ac1ad907c806304148c08267004a04842f583e918d2205c412888900620c341b1811881530a0412b829c807b0d2c19582c9007a02a41b94391a0c2078c81641c5841e071419a438f8c92205431d864321e9079e01281210936079a1c0c0cb08de01e403993c1108e0c44091821a86ff070443c437386224aca1b2c15f0861098e13182f928210d7e1fb804325a9006600c8a8286b700645f242c780320b1a082c0190209011600c804486930064344433f80322eea19ec01913990cee00c84d0866f0064265433580323062199c019162d0cbe00c8a24865b006461c432380322f02186c01915d50c2600c8a06860f0064604430380322fda180c01914150bfe00c89b285cf006451442e580322e82168c01917850b3600c8baa857700644f242af80322e2a156c01916a90a8e00c8b44853b006459a429b80322d82140c01916d509ee00c8b8e84ef006453a4273803229a2121c019172108a600c8a54844700645bf420f80322f42106c019188507b600c8bc4810f143c24981c7010d079e00c8b0e83bf0064022818b089a2bca0dccafb031629020d3c69b23f5064629884d68237046c120418f8b26356a0c6c6cb0d9a034a024c513009105ce1b8920882df0c3c78e416d8cbe080c1028e36829b00640958af88287) (ReplayFast.packedGroup 6 0x4322049c50f27e502367f982991fd1014e0e280ef05f2094c080807f041e0bcc049817d056a001c0428053011a2fd45398b691862305c61b81a91751014e35884a7283a014a046c0ef04a602341798093000e0ad42a580c900fe071417c810102be03840238a9481c344741f687f524ce08fca55409381de0bcc0e282f904a6040403f820f02be05841658afb0126152c0b886a90d661abc0c3804d01da011c07b80e1223a0fb2070cbf504ba038207bc7f70c9a305a070ca7326de30da049c0ef05e602340e282f904a6040403c807f041e057c0b080cb0192038407b814d0c060ecc08e8af3079a18ac0498a34829b143c23581a5091e1abc1c240e181922bec165804d01c203b4023814c81db03b45a68b57072a2d9a0a6d11d033a08fc9338809029906763fa8297029b0fb457b40e1a23a032c57d8dc30c560f3457985f101c206749aa8a95008e06dc14c814c833b43d417a90b681272bec2f8860d1556024c72d40e18aae1d0410c8e5b033a403a046c2f900fe03bc67e87030716038404686ab077a05cc21640e18e061a941de8173040d023603c816100fe083c0778703070a4e4426f84dd054e032406582f919fa14cc0af86b50fea1a3c04680e106220c64190868304761f44a5541c9965a092c59e408d8192032c30183b3011a39dc30681fb0b4e0722153c82701dd094e03f80ef02be0024129807f01de0584298807302be032497085ff27ba1cd418283b32955094e077853102be12b426e938b25d909361a5821a801314c40b88009079102d626f80b4841f0714077815f00fe4e04298911d041e0be4095420f88be152c9c08531152a2bdc35986a9008e0fb2106c3f304ed071607781610a2a4424188881b019602740b8836481df0bcc17d80ee836f40dc0ee8ff282471244233927d19a903be091807302be02a40d780ef05f204ac2cd808b00f2012c0ca81b5036e4e2c25886ab038a201c187862f058d07160e08520836f02a4039815f035e03bc17c812b00f201fc97093dd07660a84163414da05a07747f4412380e6057c05481af01de0be4095807f009605849e083190642053422b8122829b058405481af01de0be4095815f27820c8418c838100e6166c045807900964e2c25886ab0a42070431781b68247093401040ef81520cd40d7807300f201fc025815f05960be418181231b86053410781c501160d84106852f0c3e0a9c33c84b101de28647ff855f209a07040f58fce82470be40828afb015206bc0af81610596048c12980b103ee145c30181a526be50d41b9425383e201cc03c807f02be058407b825305424d7c188831910aa4f1c24880c507120dca129c1f102be05841d984b304a50c561e9833a860f0f4c19b42ff87a60f0a023c5d3008d0bd61f2804685e3114402342db8982011a166c4b9008d0b161ef8046857b0f6c02342ad87b2011a14cc3d7008d0a061f380468447088c140428586961f0a075c70501d509de22f83c681d303a434e426f800e0cc212dc0ad04b5003e009800e842705f414241ff8b2e0d7a0d9c5a30cb9002e0c6800a835b145440d803f0fd504e61f0804682470c0c19a832d0dd209da089c7cf0285005600a801d022504467ba82991ef1022e109801b0a9e1c0c34892ed011618b489587348037044400d40d9898e011a067c0d702721a6491e408b8a620c1a038d2ad015e0112035c3a9299248442408675107e0eda019c4830d6d00462e680710a62461a003c10504c6118400387292239001e0828353059a09bc0458d09020a098c67e835308be11840d980c901960044023935b02fa07fc15684e70a8221048ba867d035a01cc0b083b301ea404c06780d9024601ac18d81f1079a001c03e8af315ea0e7c8328e511d3640c484f8fed00661c6a0d6c10504de4d6c3b18114811709bc01f82630192032c082846126b614c404581ad284202020d6c03f00e6056c0d684ac81170414131817d0a62151c1a9845f08c206cc065883d0e9e022c3e2426f820a1ca413742a9849e2f2a137c2db020a098c67e835308be11840d980c90022011c9ad817d03fe0ad48ba867d0a8e139427382bd028a0ecc154815f025a0bc40f882090ee601f46e1806b079a2bcc17a86a3058a2bd41cf90651d3640c484f8fed03d23bcc137805723d50bd6219880f01db2d9c52580ed16990bc6131810502fa0ad41a991750ec6048a154c07300f2058c42382a8857b0414131817d056a0d4c33e917519fa032422f804505e20af417a82970d620ba44ee823e85eb0414131845f008a0d4c16d84610366011c9ad82f4857b0bc4082826308be01140be82b506a619f416d8cfd08c206cc064804726b60af417486b105eb1d8c17a42f1820a098c23082f085eb10cc260841e85e3018422942e98c560ba216dc10504c633f41a9845f08c206cc065817d05b6124424681a5109a1b6427683b3226e08640228ff10c560e24174c4071d5906ce02181b285b745d42a387831d9d0b1686e83d721790ad63848104855b04140be857280230414131835300221c9ca84831b0553032c1c48214854306d43ac80cc8503421c31d9078843f087c101408b862a05f41a986c7004611ac045401d80460074061427384b209445a085231691098e9e48104845303a412c86ea8447190c31c907c843f190c4214217842e3e843218fa8842f)) (q (ReplayFast.packedGroup 6 0x6620690130d7d004e54c85f11541003e225801300360d1400f8369089e003c0b380ad230200843d1400f8036007c22780130896003c0a28105024200649a586f7004a00c444e81e70d5e1434410871d0e46023c0734021824a09ba009c013003f0084127804a802702e400d400f867a01040d780a9008204148c08347008a003c6798095067e183400980f3003e01048c082ee803f007c1da802f00e60354147806080270d1c17d8503001e1e8c04e80130f1203ba009c347243a46040828095067e082c009805503f60a8a020c041067a006c0908279020a009404a8503089e044c09a404180820cf409081050036140c04a81230346050c01241a38536095417241438286090c12a81ec828732bc089c8291032044a009c01f020a050c0ea91b70abe0b2400981bf0345050e00f81dc8083007c00d833d05f60254020814303b607140eec80f00fe52ec023904b03c642120e2c29d04960a8a0a1c0410036025417d801f020a4ebc73b804b0cca068c16492908083109400d80950285007e00f85c100360104227951880c3118c0664041852e007e030874100360e4c00d80610e82007c1b4844b012a010417b81c524c220bc13d8118838b01843a0801b05ee007c18c844b06960e1c35682930d4e0da4887809514320fe403a9195096204641a4862b022e18ec05bcf2902b23c3a030c01b0896222422580b700360d1404a82af00c21acc97f835b0c563eec80b905703ba0e62030c2bf055e112c00d8095068a02dc1c386f7227a1ab40e2832d00c202c442782a4857f006c00f82f707360e1a157c44b2666006a05bc10506a202b405b83ee854b011413dc35b022d048e157825506450186030813d232a0a54091801884b70a5468482a4848f078c81a4225a0d607a40f781490332430a077c0ef02c507ee082827b048e0d8a0ebc239019906ae0628214833f167442e416588de034205ec149050204e47f44091857a3dca02bc3411b06207c3fd87b7102e1ef441285f10d86142c0b283fd089a185c29782bf227e067c489844326e21e34322843f01220ab42518057017a496c17f415da2ae0574248419381921f2a094c34b043605bca548194822f100c20940ff8a3648a407f40eb83f604e415e909c814b078c0f48fcc807b0324065803d0b760fe48e882190252064c05280530bb602a42b085030b664b1c41740a5807a032c1fc85bb23a2086409486ff0326029406485db015205fc07584b102320d2408b86b31e99064e14b80eb015104a601e83f9005716ec01540a5807a0fe42dd80a50057176c4048fc902fe00aa08bc32502b20cc2052c03d020a032c1fc85bb23a208642e884470c26125405287a302420f3c13d825505a103ae1fc844f01d620ba052c03d0b760fe406591d1043202a201ec1ab00c20b1c03f846108ba011408b85c72522075c372844f04b63edc7bc803d0149045e06586ff03560184163807f00f6118422e804502520324199811703263e22094cfa921f2096c0aa81591dfe42148ca923d06fa04a488788508327045c0c98f68822f01fc22e804508c201ec03080cb04b608940aa8edb01ae465488781172491089611281e505460e6422791950f450cce7528e711d1607940aa815904b60e647308e9122d24654094923c858f1bfc01741ab8dfe06ac01785c700c6118494881d7089e006a0d5c0cb019206ac017807f08ba0114163833506663ea40a78f44866b39c40a78e64866716b41998f691c6607943a94333829e064c79142c79f2e053c79f41ab9d32393c84e902f215e020c2dc81e50fd9035606491f3071d02d696e855f223a0194020927b038202040d580d5016a0eca12dc0a9058e096c71e402f805e09d4162909c86633e2414c8f96865f18d486f8299217d0cb61879314864b408483790631fbe3a440b6879482e7150c2c6402b805605cc74243218a2a34141bc431f95ee1454682859085ab0b54574431d95ee062c51e40a3882e17d4516818b0145036606c8132861b455430640f98a2a03e2184c4311d750c0625d813285f3279c68e89e085df01fc02240a381462aaa173d1a70d4e12aa167c60d04ae0b3c1408274846b08d41ab82ee859f438c16290c484eb00bc857419d809a071c076416184ea28b20afc15f0a8606740b042bb8212221a094c4db09ba489c255402f85ea0a648664019820a00640178133084a04a4186401980320c04197830905ce0e5416782ba824b15c492f916682330cf4022811900e32744092807113420c7417c89ce863b4e843e789c1102e113c41289131379049619e8071008a144422f811913a226844dd85e1070602c44e788930eae1de409292928637041c17890c68067120c01989f886232744182c39706790c0e18792c485f30414384854b08be0112179c9db04aa27ba08bc7a32a4a045a15bc2b70942127479d42a7854e3a8415e8e9e854f0a041628e9c84bb0a641628e9684a7542ca6a8186841f185c5b7416182c23e1a035c07f00d5081e67591dd089245da099c333040e2b141c1813315e9081e1278a9a83f7431414c90a6828717cc0a141c58636514c0b7405385f6014a0dbd1fd165106a60a68f9505323e1a0cec2f505023e120b0c1391f3d057e7c882f51f61053616282f51f0503de73682991cd503b602180930769038607082bd053242aa070d0a10272) (q (ReplayFast.packedGroup 6 0x97421e90b10c56451c62a8275004e0b843394085819601e403f804105320af416393d70182082c070812b020e29cc61883fd08f2021457d40e180fe16ba060c31108ce056c049404181e603bc163807f00f201cc07080cb0b1604841bb804100aa1e0c0d080c104862a5417c8197253e0e3486782f5213d0306039807900fe03cc07080cb0b160484163804100aa1e0c0d080ef06ee014c06080070402082c0b241a183de078c04690370b3e25f20b2c07f16da292c5b2810900ae022c5b740c180aa4ec4306808d0e4e08ac5b28b672336083c03b909e808303cc07782c701c204841bb80cb00fe111c0298165005e01040d28213018202340d083871659084e73b927b0abe15842d18213088207bc84d8e5321a2081423b832a834b0ddc02980072376100457d410996ce0b345b44041858e111c065812101de0ddc0b2807f00f2090c15d821902121554020952308d60eca084c1a700fe042414681a509da0eca15dc1a11cee0aec93d41a1805e03040468b2d03421102046c1e903de02320b2c07f073a01341d493d7048608640608a2d02ca07a47ac416596622cb41fe81a108f22cda007c165001d00ae015800e816b02d40074321a3b6003a0b9c173001d06760ce800e863f0c7c00743198642003a07cc0f9001d0c46a90800e840f081c00740d181a2003a049c093001d03b6076800e84a7094c00740118022003a0c8c191001d06b60d6800e801300240074305a2ee003a17dd1dd001d061e0c3800e841b08340074085810a003a17cc383001d0bde22c800e85e70e2c00742ef87d2003a172c56f001d0b66211800e84ef09dc007417182e2003a169c3cb001d0b46316800e809301240074087810e003a163d381001d043e087800e857f156400742af92f6003a152c827001d0a8e9b0800e853f135c007429d8afe003a0bac175001d0a6e249800e852310a4007427b85b2003a13cc3c1001d01f603e800e84df1a140074267a23e003a127d24d001d092e956800e84874b9c007422b99fa003a105d389001d08069ad800e83f7356400741ed9036003a0f3cfc9001d0776927800e83b7153400741d58c22003a0e2d233001d06de8be800e835f14c400741a78a1e003a0d1c533001d0686386800e832f1c1c007417788c2003a0b6c45f001d059e22d800e82c71c0c007415f8a96003a0a6c547001d050e2a2800e826b150c00741298a82003a092c515001d048e288800e8243003c0779381001e01fc082802b00a63564065807901920ddc09092e7071602142d78afb2896086406081a7175e185c86b4121801e01fc082802b00a6356403c915701ee04840cb80c1174a2cb403b81e91fc90486007807f020a00ac0298d5900f2455c039858b109608640b786730bb6108c0cc841d025216f41e6909f2076437414f87f681ef2d9c12a824f174e2f340b7841c81c3003c07980ef2702014c03f854b0c22013407b813905ea430c1bb8d591f92431c35680e1104e11dc38040f7809a0bc484c40f3801e4e04029807f01e603dc308906b009a044e09c905c81ef03dc82e878319aa41bc31f906c81ef003c17a906d005641c4082863520dd03ce00780ef2702014c03f82bd058a0a6407980c9019603dc8308e8d005654a207bc00f058a01343c18cd507524f5c0b68219145a39140ad95211e56127c55940f3801e014c03f8611009a417a077c00f2702014c03f807901e603dc0778f72820b01547fb40f7801e03cc9c0807f00f2041406480cb01ee38c473681130352053401584190456048400385570c6a0cc2090c00f032e3d5c0f4820116524f4430b8b3882271e0c66a8f970c7e3e5207bc00f019601e403f80c900a60b1414c80f7009a1e0c66a83a9076e143c7ad82910432168403581e928663eb207bc00f035203dc015843d1f1504160078611009a04060808f9305323e12080c2bd02723e0a079ca19001e4e0403f807301e618442a2804d02bd03ce00780c901961bfc93a92dd0bfe015405a84f5052208640db40ef858a0a647b891571eed02460078541233a02447ba40b9801e01fc03c8175270208346498100815b014c0b1407180e23e4c1408f9480e30af41628f9e80ab1fe400381fc80670c14007803300aa0e0c038872d001e4d6c4d04071801e01c407789d1006602e4056804508be0bc4079863f1f3d03ce634867b138501c6038800e81df003c019805507061cb400389ce8173003c0228191023202e4509825913c502e600780ad008a117c019821f017254d43428a230de203bc24e80388173003c022845f023202e439540ef9f2a190c7c940e7801e171c28881e10856034a06ad2f5090e08fa056c045015a046405c8060815b003c019804508be0c449c085312236185c0568fa3057a3e62056c00f008a046418886e70b76466c05c8492806700cc05640b981621cb2019c00f008a117c0578909007e03348c0935b04ee124c05c9379021a00ca05cc00f008a0c440578177279646049ad81a105e6508c4df88291032096417c40ad82321b0412c89c28153003c28885bb1fce4414314408f811e08fa04ac00f0a2216ec133408f8d4e0a5c359836d056a178c6fe4061801e0fdc13b4055912218ac7dd804b05a626f2025c70f001d0106007850f0f4d00c6389800e804b4e440074021a6c6003a00fcf0b093e3dca00dc06523ed) (ReplayFast.packedGroup 6 0x1cc03f80530012139426d81af233a0064009820104ce05d40c18025004e183401482bf020603b2014c0bd008203ac0f48440804f01fc0298073001206bc8ce8019002605d403c9157008207ec01283190402139408082cd06ee2bec3068141005203aa012c0f122a9004e00481a3002600ec012820b0799009601d801900fe014c01280c500e600240d7919d004e0a9c00986130346011c035820f08760762035c1852439011e0098613004a031411f804700f2070473b855f083a0db49484047803201fc029802500e600240d7919d004e004c3098047008201ac0468449071d01ae00481a3002600ec10793af0719011e03f9289071d00ee01380130c26014c01280c5003201cc03f8009035e467426d84e500f204ac01d83a1008e01ac05880a101560b8c07a94a528261dcc0988241274d011e03f802500a601cc00481af233a0064013803b074204ac0d1807919264b5488c825b012d00ee0d483770081009e012801902be01fc03c8073004e335494494c501421ab4043402780fe014c0fd8013004a031400c8073001206bc8ce81a3004e083c01d812703d2010602082bd0225010682f829920d500ee0048053004a0314009802703f6184c0d184eb033208fc1e64027801206bc012801902be01cc03f919d09ce014c03c812b056a1ab401380b10142081c3774027820a00ec0754013804a00640af8009035e139c029801303f601fc0f385d100e6467403c82b50d5a009c8ab82f1218e0a64854403b8256095c04f834b0b1d009e029807300fe467405880a1040e009c377812a804f2bec013825506362ea2013cb2d149617cc020401380a60094062801902be01cc03f8009035e46740d184e700f201dc0e282b500fa451c01d93c30606004c8a9927b024e203c02382fb01564b5407e812b02f2060457d8b2d27422dba009c053004a0314004807d00e600ec9e183030032057c15a81c500fe06bc8ce81a309ca01e4058809f03e2215462a802701d6021412c8012810b0424178889f03de0b1417a905c807700240d1914700fa00640298025018a13a403f8079010a02cc17581c10075021600481a3228e00640af82b5004a01cc03f81af233a139c03c9153008e15b496a82fa808f0edc167403b85e20762012c03b0032033401280bf00e601fc00481af233a068c26d84e500fa011c03b81c5191e04ac1e6407780ee0a0416290c680ef433c15e90e4808f00ec00c80cd004a02fc0af807f001206bc0d184db09ca014c2e881fb0d5a0ad46478291025633541e68afb053617ac4408a6100830bc41e7403b8032033401280bf011202ec0af807300fe00240d7919d034601e4106804d00fa071415a803b020a03ac0208a9515f617c41544041835e04ac1268256807700ec1ae827280770f3454a82f1008e4392012c00900e6006406680c30c06057c03f81af00a601e40128277041a0be4185812f038e094c05c86ad0bde2a544078237044607640f48fca804b0024272807f00f201cc0128027838e024a012c07300fe0024272819d00320334061860302be06bc8ce84eb09d2014c012844f06da05ec132812d057208dc11780ad294a04ac15a8321046a0e3c11183e3011a0422012c07300fe0024272819d003203340618603035e4674274805300f20094a6b82e301ea009c01d8fdb05c208cc11c8557043e088c1bb82f10212011c5ea403b8c1a095c0754027800e0d3c9fa40258032057c00481af0256082c15a807f00120bc400c8073035e46740d1805300f22bec0138025021206cc0ec40278056041414b944b01d60e9c01340258d7604242b181c103b10066004812900a6009400c859502fe1ae200cc07f001204a40b68079004a455c015810500a60e1c06580c909ca176c2b585690b8216f435c801904ce05049c98676803308fc00c800705de527a00cc1a3047e010457d83cd09ca01dc5798c93012617c400c837f2112029401d407780820f3457d80f715e601dc2f890b6808309641288b491682291c02b8b46804b014c0048129070e032c03c80c902da01cc0d781a309d613a427384e5004a01548cd8041010a546405a927b28a231cc10483b31082066ca5240b5901e00ec003820104d60d2c0958a94810b05b402a819306da178c20e860a8083014c78b402580a600240948387019601fc064816d00e606bc8ce84e709ca00941d4819d04320474a554025805e18fc86a829921690026029807f00e60b1c012820b0012032406591a724ea4b742ff80b500aa203c10c803b84920722004c025058e01fc00480cd23e600ec1c7807f008100ee50c80248013002401d80248013050c0be82c700fe009403c807314324b74004855f0ad2027c307838e8083015496e4009a33a1e24004403b80fe01cc7ff4025858e01fc02082bd058a0a64012815f03aa013485281e721520b1c02681050c6a03aa012c04101e603bc16380530192032c0428025070e05340be837700e601fc029804d055e162c14c82c502ca00ec03f802b03d2078c060823f1f8a40c42cc82d9079903063708fee80771af435f808d0722172c01d4025841603cc077807f058e010406480cb010a013409a8377056a2bec0128299018200ac08280e1004e42dc21e8e9881c301fc082802b06ee0134039858b040208640b78165033210740f183cd2061030657d8299058a)))) (q (q (ReplayFast.packedGroup 6 0x10dc7bd86f10d4e044200fcf0b003e128450c84a500e10216017800100ea01240a28155029e3abc794806f03be03ec07f828f06aa00a403f8f2c80df00040e24049805e048c14f826f02ce13942738049053a031c9f7806e80e3156c01c406f82ce0a7417b806f029e3ca431d91531e5d01be7ba863b22a63dea024c02f053e068c0b3826f032201247568f750602038c18c804b02660ad4034c06914a60964539406980d211546204069839a051a024c02f032209bc1808027809601ca004c2d305f500160138045000a4a8c00080630092057c35386b300120494172824f04ae0c64006c00d02b2053c24e8f2d064e41ba004c00102be1acc3568027008a002413d8069029e01bc79683f700f60a440aa91e91dcd01be037818b02c101a601381590089018e000826280930014951800100c601a409282e5049e095c01c831909420122034c00504ae00149518063004e0114004800102be1acc7bc815102ae3c4476080d707e201ec7f88035806a00c2031c0010641012624e8f11064e3e5a01fc2591719001601f85bb0092063c00482d1000201ec01686a70d5a1acc03186250c5617740fa817100120fc400980c500ea0114100804904f600c40028741065a4f1c059804d04b204540748afb08023b9a026c2dd05be2fd425d8bf2800b0884000800907e2004c03a8045039e08042ec818d04f6013482880691a12021418e803900e23df47b18f791e16161c0024085856e077c329407185aa2bda031c5bb043201c43a080630c4d00fe0048001034e020c1fb803f0915020e000817080f310dc21e8e8e80ef09fc08a407184320b84a25406383ea0932026c295009a4a2c13081b4807b018c57b841b007a051c2ae8c5680c7047c1e88a330fde051c099405f809609ba026c293052a0d2c945402f805e4474004800100e200040af802f002600cc16d8319009601da023c1511e7500f64d8807914d500ae00083ed0c860ada004c02b001200bc01e8d090026010c4058033008e013411f82db158d01360098033001200bc93781ff0002017c0af81d500961a9c3598117009a0c6418e809102a23c3c15e8f0c809b00bc93780010c760ada023c013006600040048cd502460a8c017803d1a1208840af86b3082900f600481ff19aa00f4272927d000200fe356815e807b00241638cd480772f3c12c8b42806b119c06d402f801206bc01782c7009900be00081dc805b00040af4009801200d401680130066000401d8eef02ae00ba01dc009006a00b414c8013006600ec0aa8157000200947ba403b8002286477a402d806a00240098033000200b40aa803b00023e1201dc0010012004c0198035005a055417a8f9e806b00240098001007e00d401d8065010100d60008a19007a125479b82991e75002609c82bd006a002450c803d092a3cd201ec013006600040a78100801300d401f82810272004c000803b00663e1c004814f024a069c8f48f38806b0a0409c8013006600d477881551f0d00d60098033006a04e40ac81571d7100d609c802f802600cc0128edf02aa3dc2012c001004900b677782f51df5003e091918b107e035c01640098002050c0d7911c800302240d38177000244749708009035e119c939883f24c10006044816d02ee003c66a80430f060edc000808701250006044816d001e335400980330f0605dc0948001005e00d40ac8155029e018c0728047058a3bfc7a2803d2109018e017800f0f0605b466a8047011205b40078cd5002600cc3c1802f02ee00d40a78159000204a416286351c0202b48438f47007b0ac44328d08806b011c162914c805f003c0bb816d00860edc0438088801f032c0b68177006a003c0098033007a00bc0468085035100f601a817700c600ac01e4063802602240bb80630d5a020401f8490807b022401a803d0d66004c01980c9047e0bcc35684910083342420a403d8252119c41e82e6806b05dc01a80b502da05dc0828177006a00f40648041055a18e485f4041812e43ea01ed0d50c72437a01ac035011205b401e805505e6466a01ac0c9006a027c0bb802a806b17ac04484730196010472c8ea7216a020c1028411006a16241d58098813f17ac0bb80b48127027c04980a4816b0cbc86d8299217502b67d581551e0102160568085000e455405140ad832e0be43154041808218fc01e40418c7e05dc02040a58c7243fa04fc09321f1025e21e8ea6812718fc31a90fa811b00bc31a863f008e0a64858408982ee004c06c8032810f0bcc8a3408582da01fe12b8201082e17c40dc4079823e28f2039c31f0639008e011809d035901ae42f8227151d00a6100830c803312747ca400f8bd60394035800f00e60ad400c80451fe200a406c40738252008c06f840502e5003e15a806b00e6058c62a860d040207f402580190f060114007807f0aae01e203fc16325b64e2c0c982e8801f01ac00c80450f06032c15a80730bd60394306820103fa012c03f80790052003c9d5407f807e04d435986ad23a20a140ae811480f306a403bc2db063901ce0fe92dc80d70ad40fe92dd00e601ac01d40738086204a035c2b50aad014e3538030808f0e8c31c86352199010617a8639216d00ee02082810075010602082bd0272426a020d0a50532430a01dc2c505ea4262014c1af034e054a004c1af00110096359815e8027) (ReplayFast.packedGroup 6 0x46017807b00ea004c000923d035e0b940678034801700040ab81591d79000e003804d005e0004005801107f60764a1a8075000600743b690510ad60024143401d8002211400081ef113d00460058201000e011c026800100220664007815910610046005800700020524100804703d2003e000801f1ee9002e0038047006e000400e800b001e4a2c0f48148801f00b40cb8001001e3dd403c801f018a092a005c00b0dce001c00e80470c2e003c16f825500210076017800107f633ac0ec4011800e00b4023800b0dce185c00782b5175a0b745cb82d7173e097c00986a70d5a1d5418781bd069a0144516806d00ae11140048ba4801f00bc000907d00f6451c8a481bf001200140ec400b805a096412a8163175d001e0128001005e0fec0168069000e05c4018800b005e0004023803704f601cc15b8d0902aa127477e400b80023e7c31f821f1f420ad491c40078002002c0a48069004a0b2c0098201000e086419680c502e200c400882f9083a35ec0f8823b0c26005c15b800f0d3e00fc5b440118002009400580070432031402d802f07f618ac01e4007800e002c0178001004a0fec2ce801d018a02c46ad8011007b010c035401d805a1abc01280690016020c000801d03e21d6a00ec3730c9e00c400e8001005e0fec3f8859d03b6001c100802d008e01340098215061e0df41a5803d27da13346ad82b7001e087a01ec0130002217403b80090d821bac75e401d862e0ca2005c05b00d200bc0008025005a01d43f883fb05960134a1a87d707121694675827d01f2076c003801d001601641bd82ed02e217ac00081db008e004c018848f009204f4360803d1e1d007600080b102e2123c42e400ba86a09f467585a505060004027816f0362086c315800b032a173c00e804280b7058c016401f805e01ec00980011dc6007c06b91e903ba3fc2026c02f02d605a40c44049830e385c00483ba808f004c019403780b6000403290c3005e0fec03a8dcf002600dc0f281eb206a052400b85750fae3cec2b58ef5029600240224037805e000403290c3008e432c2d580372192160494787f3233e004c7c98171006201247f880d71dea061c23d815513c10126000802f1e760adc0a78314806f000403290c3005e0fec0168013006e50d40a481eb1f260124357906a809305641bb804913b500de000802f00ea004c07c8037009a09ec3608f92806f09b400080652186011c86585ab005e0e2414581491dea07ac2c28037251e46b404d4047800200b402386a12191011e000802d008e1aa4835404780020194861802f07f60214a1a814903d6004c138808113ae45ac02340858002004c136806920d60134040916b1e7605440194081800201948618581005e48dc94787f323723e4c0ac904080d31aa40164065805a1acc02dc001002641ac01981591f250136000906b1b9e08941234043805e00041fb80cd008600bca8c83f700aa00041c74011800205c40178075047e4a8400b801107f601341c74011890e0044257404d847e00b42ce82b500aa4ac40349290807f1d7417e864704f200fa024c20b02310056051800700fd003e03989ca8013004c040802f0092000400783fb075a00240918033009a050c03e821f071e109c0668067002a053c0aa80711d61013605780230ead003e01780650002016c004801300ca000405480810246050c0b8815f03462124353844900ea00cc05080ab0e32021409e8d09001e037435686b3052a0b041808367038601cc0268f7a810b004c0048065000202a40918143034600cc0128414810306bc16340718c76190c7a34069847e0db40e84009801201a40174009805e0024000802b043d01a6009803305f201a41d68191010d010e213838e8057004c0008075008607dc0c48069075e00cc0248123043a0214015836d04ca020403885c301a6466c11683ff085e0314181812722d61fd40f4801e80e301a40fb818906da02040918049075e004c0008075008602141d682f9001202242e383a501ce063409380af03d607a40388d0905660a240aa8ee4811347f4043c30100e500ae091804900d207dc1d78189000201d4021821d010a4f0c93382f9001200ac67580810162075a015c013027a00cc02491fd005601ca042c1af08de4fac21a80308103000ca1a8fdb19d501c600093c304620994161817100ee0aaa034c049001200041fd802e80130004004806587ee00ba004c00900ca01a411f82970b820db408d4069818a016a004c5930011019610e809480bf07c48a5823f061e06aa02dc2d306090126024802f00b6059c16981b680b700bc50c805b0162017c1f581670246004c057803304de0a7c0c882d302e200444248dd323fa0b2418e80c70601017e02f802e80b700bc0b382d302ce081c1f5810e80930194013404382d202ac2c5402787d6010c0098080803f00040b8801f035e12b450c805b029e012200fc01f0602009a024cf290c863caa013c31900e200040af802f00f6007c0248145004e3ab47ba80e3022a0a9413d82b51c220eec7b8806918a22a042058c5680e304fc0008071029e00bc00f80491e56156c0cf863f1e5901c609f805b80023dd43218f76803f00bc00081dd010a007c7ba8f0b02be01d4239807100b63dcc50c801b03e5016e01c805b0b6a0bfc3d5919f060d01c67ba91891ee6)) (q (ReplayFast.packedGroup 5 0x5c40af800f013a002c092824f0632002400381bb22a2061c920807f0d5e0032007c00b001200040178003024a093c00d80cd03da01ec17281a300fa00148a3810d07760fea005c0090006080405793cb053648e413b400380020a940378009229218ac003802f00260004360802b03be005400183f10b8a288c87181e503de053c822800f0dca3d02004c02f04f6004c017800b07e2000c00082d307ee001c00880190d82077c004810f00c61cba00cc02f0402005c0578060802f018c3064011802600cc017800b07e2000c00082d307ee00b400382fb03be0494172824f03461acc35686a70522008c0c482690f5e17a418981f900820082005c0630016005c0178075230e15a42af800105a6009c008838e801700bc13d800b000200bc127817d09c613840098191008a005c0d782e5078a077403a8007082e077c09986c1071e1834828801d10be0b2c1088663019a0d6405d8523054a290c0a38afc8017004c0178191000206bc172824f000e01bc0ef86c1071e51440ec800b10bd005e0178001002e06440ee83fb033e0e3a00bc0350006005c31d90ce802f00bc13d8013000600cc00b8d09086e02b200bc007002600cc0398003093e01c2003c00100620064101802f005a01ec03a8019004a005c00385eb01ca004c00083f707e2000c01986a70072031403081cb0052012c02a80630d661ab43068291003e074c09e8036807300b411f808f02160a5a00fc2970466414420782290c763b0a00cc001054a00bc00b801b00620094110800713ba451c8a4919b1f2a07842d485c3003e3d9c01c8d2900ba1dbc3d6801905fd00c601880358c86000a018c017003612940128017090e08fc06a8007018a09dc02a4025800e00bc01680350d4e00e4009803300ea1c641f88031004a005c01e8d0900ce04f409d830909ea09941608367093a00ea01ec013000e00bc01a803307e2000c0188025006f18ec08b40358002001c10f8031805e4a7c03e829f00a90096000815f054a1acc315821e803f15ac0048054802f00bc000817102be005c1f88052802f00bc00b80070322015494f8001043d005e0038001005e093c0be8191002e022c62a4017805e001c00b819100aa01d4000824f02fa183403d82a1026e4a4406e8013035e0b940ee91e903e2057c0b8823d00be0c3c9aa87b900620fc410f40178002057c003824f0e6a1bc4353821e8023181c08786088017005c3fa8734800f00bc000800700060fc410b400780020a940178217000e0fdc04a8004800f18ec3208fb28007011c0008007001602dc005800102e203440018245006d002e0038047000200440058ee31ee9) (q (ReplayFast.packedGroup 1 0xcc000800b0006080400b4001805e09ec0048001000600bc17281a3228e003c053800b024a093c00d8007077600141fd4007805e01d4000800305ca) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34802 : (runProg 6 (evenMask 217) (s34802,get4 s34802 0) p34802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,Z7542,(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),Z4980,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z5615,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6658,Z2778,Z2778⟩⟩,⟨⟨(R (R u68 Z191 68) u84 84),Z4146,Z7710,(R (R u68 Z191 68) u84 84)⟩,⟨Z1342,Z5172,Z1342,Z1342⟩,⟨Z2170,Z6082,Z2170,Z2170⟩,⟨(R Z3020 u60 60),Z7089,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z497,(R Z4280 u84 84),Z7846,Z497⟩,⟨(R u29 Z1469 29),(R (R Z5270 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6262,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3294,Z7279,Z3294,Z3294⟩⟩,⟨⟨(R Z718 u80 80),Z4616,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5388 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3582,(R (R Z7443 u64 64) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,Z7583,(R u65 Z27 65)⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨Z1962,Z5697,Z1962,Z1962⟩,⟨Z2828,Z6694,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),Z4188,Z7738,(R u72 Z277 72)⟩,⟨Z1370,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1370,Z1370⟩,⟨(R u44 Z2199 44),Z6132,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3079 124),Z7146,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4334,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1493 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),(R Z6309 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,Z7324,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4904 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z5449,Z1729,Z1729⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3639,(R Z7463 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4059 u84 84),(R Z7604 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1198 u88 88),(R (R Z5071 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1999 39),Z5741,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6962,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4211 u15 15) u79 79),(R Z7767 u64 64),(R u72 Z332 72)⟩,⟨Z1408,(R (R Z5225 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u44 Z2251 44),(R Z6176 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3105,(R Z7197 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z563 u79 79),Z4422,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1510 29),(R Z5331 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,(R Z6343 u80 80),Z2469,Z2469⟩,⟨Z3424,Z7372,Z3424,Z3424⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4925 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1783 39),Z5494,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,(R (R Z7488 u64 64) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4096,Z7691,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1286 93),Z5104,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),Z6034,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2976 124),Z7048,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,(R (R Z4247 u15 15) u79 79),(R Z7795 u64 64),Z455⟩,⟨Z1434,(R (R Z5247 u15 15) u79 79),Z1434,Z1434⟩,⟨(R u109 Z2316 109),Z6218,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7239,Z3207,Z3207⟩⟩,⟨⟨(R u68 Z605 68),Z4547,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1564 29),(R Z5358 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R (R Z7410 u64 64) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z993,(R Z4945 u84 84),Z993,Z993⟩,⟨(R u44 Z1829 44),Z5566,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,Z7520,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7552,(R u1 Z9 1)⟩,⟨Z1128,Z4989,Z1128,Z1128⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R Z2782 u120 120),Z6668,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4152,Z7723,(R u65 Z232 65)⟩,⟨Z1348,Z5181,Z1348,Z1348⟩,⟨Z2182,Z6092,Z2182,Z2182⟩,⟨(R u124 Z3026 124),Z7099,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z501,(R Z4292 u84 84),Z501,Z501⟩,⟨(R u29 Z1475 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),Z6274,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3302 124),Z7285,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z722,Z4652,Z722,Z722⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5402 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6436,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R Z7448 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1156 24),Z5049,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1971,Z5711,Z1971,Z1971⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6708 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4194 u15 15) u79 79),Z7744,(R u72 Z285 72)⟩,⟨Z1383,(R (R Z5210 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨(R u124 Z3085 124),Z7163,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4350,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1497 93),(R Z5313 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6314 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,Z7345,Z3372,Z3372⟩⟩,⟨⟨Z894,Z4910,Z894,Z894⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨Z2575,Z6524,Z2575,Z2575⟩,⟨Z3645,(R Z7474 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,Z7610,(R u65 Z68 65)⟩,⟨(R u24 Z1203 24),(R Z5075 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2031 39),Z5772,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2921 113),(R Z6991 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4219 u15 15) u79 79),Z7773,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1412,(R (R Z5230 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u44 Z2260 44),Z6184,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7201 u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,Z4462,Z568,Z568⟩,⟨(R u93 Z1530 93),(R Z5339 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),(R (R Z6348 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3452,Z7386,Z3452,Z3452⟩⟩,⟨⟨Z959,(R (R Z4930 u15 15) u79 79),Z959,Z959⟩,⟨(R Z1812 u103 103),Z5532,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6566 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3726,Z7493,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4119,(R Z7696 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z5122,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6046,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),(R Z7069 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z472,(R (R Z4252 u15 15) u79 79),Z7808,Z472⟩,⟨Z1440,(R (R Z5252 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R Z6232 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7246,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4564,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5367 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7418 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1000 24),Z4952,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨Z2731,Z6606,Z2731,Z2731⟩,⟨Z3765,Z7525,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7558,(R u1 Z18 1)⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨(R Z2786 u120 120),Z6678,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z256,Z4163,Z7728,Z256⟩,⟨Z1355,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1355,Z1355⟩,⟨(R Z2186 u108 108),(R Z6112 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3031 124),Z7123,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z506,Z4314,Z506,Z506⟩,⟨(R u93 Z1485 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6288,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u120 120),(R Z7302 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z796,Z4671,Z796,Z796⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5411 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,(R (R Z7452 u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7593,(R u1 Z40 1)⟩,⟨Z1187,(R (R Z5060 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨(R u56 Z2841 56),(R Z6937 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4199 u15 15) u79 79),Z7755,(R u72 Z289 72)⟩,⟨Z1393,(R (R Z5215 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2239 u108 108),Z6154,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3093 124),Z7180,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z546,Z4366,Z546,Z546⟩,⟨(R u29 Z1502 29),(R Z5318 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z6328 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3378,Z7351,Z3378,Z3378⟩⟩,⟨⟨Z907,Z4915,Z907,Z907⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3671,(R (R Z7478 u64 64) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z4079,Z7625,Z88⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5081 u84 84),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5796,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2946,Z6997,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4228 u15 15) u79 79),Z7784,(R u1 Z408 1)⟩,⟨Z1416,(R (R Z5236 u15 15) u79 79),Z1416,Z1416⟩,⟨(R (R u44 Z2267 44) u60 60),Z6198,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3179 u64 64),Z7207,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u44 Z575 44),Z4518,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1534 93),(R Z5343 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,(R Z7396 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z980,(R (R Z4936 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1817 u103 103),Z5537,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,Z6572,Z2628,Z2628⟩,⟨Z3733,Z7498,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4124 u15 15) u79 79),Z7701,(R u65 Z130 65)⟩,⟨Z1322,Z5141,Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,(R Z7077 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z483,(R Z4260 u84 84),(R Z7814 u64 64),Z483⟩,⟨(R u124 Z1446 124),(R (R Z5258 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z6240,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,Z7251,Z3242,Z3242⟩⟩,⟨⟨Z685,Z4587,Z685,Z685⟩,⟨(R u93 Z1594 93),(R Z5373 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7434 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1070 93),Z4957,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1854 68),Z5599,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2748 56),Z6614,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3794,Z7531,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7565 u64 64),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),Z5015,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,Z5658,Z1948,Z1948⟩,⟨(R u56 Z2796 56),Z6683,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4182,Z7733,(R Z270 u8 8)⟩,⟨Z1359,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2191 44),Z6120,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3035 124),Z7132,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z510,Z4326,Z510,Z510⟩,⟨(R u93 Z1489 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z6298 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,Z7312,Z3324,Z3324⟩⟩,⟨⟨(R Z803 u8 8),Z4692,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6502,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R Z7457 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4054 u15 15) u79 79),Z7600,(R u1 Z44 1)⟩,⟨Z1194,(R (R Z5064 u15 15) u79 79),Z1194,Z1194⟩,⟨(R u39 Z1984 39),Z5733,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6950,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z298,(R (R Z4204 u15 15) u79 79),Z7761,Z298⟩,⟨Z1403,(R (R Z5221 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u44 Z2244 44),(R Z6168 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7192 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4386,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1506 29),(R Z5326 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R Z6336 u80 80),Z2435,Z2435⟩,⟨Z3413,Z7356,Z3413,Z3413⟩⟩,⟨⟨Z928,(R (R (R Z4921 u15 15) u79 79) u84 84),Z928,Z928⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨(R u49 Z2591 49),Z6548,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3677,(R Z7484 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,Z7630,(R u1 Z102 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5092,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 Z2047 56),Z5842,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2970 u60 60),(R Z7026 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4234 u15 15) u79 79),Z7789,(R u65 Z440 65)⟩,⟨Z1424,(R (R Z5241 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u45 Z2312 45),Z6210,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,Z7216,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z584 44),Z4527,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1553,(R Z5353 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6370,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3472,(R Z7403 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z986 u84 84),(R Z4940 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z5545,Z1821,Z1821⟩,⟨(R u124 Z2668 124),Z6584,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3741,Z7513,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4132,Z7706,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1330,Z5151,Z1330,Z1330⟩,⟨(R u44 Z2151 44),Z6068,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨Z491,(R Z4272 u84 84),(R Z7836 u64 64),Z491⟩,⟨(R u124 Z1455 124),(R (R Z5263 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨Z3261,Z7260,Z3261,Z3261⟩⟩,⟨⟨Z694,Z4600,Z694,Z694⟩,⟨(R Z1629 u64 64),(R Z5380 u84 84),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3569,(R Z7439 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z1083 93),Z4968,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u68 Z1863 68),Z5606,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2768,Z6624,Z2768,Z2768⟩,⟨Z3823,Z7537,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,Z7543,(R u1 Z5 1)⟩,⟨(R u24 Z1108 24),Z4981,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),Z5619,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6660,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z4147,(R Z7711 u64 64),(R u1 Z195 1)⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z7091,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z498,(R Z4285 u84 84),(R Z7847 u64 64),Z498⟩,⟨(R u29 Z1471 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z6264,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),Z7281,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4619,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5389 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R Z7444 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7584,(R u65 Z28 65)⟩,⟨(R u24 Z1151 24),Z5036,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1963,Z5701,Z1963,Z1963⟩,⟨Z2831,Z6696,Z2831,Z2831⟩⟩,⟨⟨Z281,(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z7740 u64 64),Z281⟩,⟨Z1374,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1374,Z1374⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨(R u124 Z3080 124),Z7148,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4336,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1494 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6310 u80 80),Z2382,Z2382⟩,⟨Z3337,Z7327,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5454,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3641,(R Z7464 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4060 u84 84),Z7606,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1199 u88 88),(R (R Z5072 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2001 39),Z5746,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6983,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4212 u15 15) u79 79),Z7770,(R (R Z352 u79 79) u103 103)⟩,⟨Z1409,(R (R Z5226 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u44 Z2253 44),Z6178,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7198 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4426,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),(R Z5334 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R Z6344 u80 80),Z2475,Z2475⟩,⟨Z3427,Z7375,Z3427,Z3427⟩⟩,⟨⟨Z936,(R (R Z4926 u15 15) u79 79),Z936,Z936⟩,⟨Z1789,Z5501,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6558,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4099,Z7692,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6036,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2979,Z7054,Z2979,Z2979⟩⟩,⟨⟨Z459,(R (R Z4248 u15 15) u79 79),Z7803,Z459⟩,⟨(R Z1437 u60 60),(R (R Z5248 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2317 109),Z6220,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7240,Z3208,Z3208⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4550,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1566 29),(R Z5363 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7412 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u24 Z994 24),(R Z4946 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z5576,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R Z7521 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3855,Z7553,(R u1 Z11 1)⟩,⟨Z1131,Z4997,Z1131,Z1131⟩,⟨Z1936,Z5636,Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R Z6672 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4155,Z7725,(R u65 Z239 65)⟩,⟨Z1349,Z5182,Z1349,Z1349⟩,⟨(R Z2183 u108 108),(R Z6098 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),Z7102,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z502,(R Z4294 u84 84),Z502,Z502⟩,⟨(R u29 Z1476 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2338 45),Z6276,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3303 124),(R Z7296 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z789,Z4656,Z789,Z789⟩,⟨Z1659,(R Z5403 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R Z7449 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7588,(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1972,Z5712,Z1972,Z1972⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6712 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4195 u15 15) u79 79),Z7745,(R u72 Z286 72)⟩,⟨Z1388,(R (R Z5211 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2236 u108 108),Z6146,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3087 124),Z7165,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z538 u15 15),Z4352,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1499 93),(R Z5314 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6316 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3373,Z7347,Z3373,Z3373⟩⟩,⟨⟨Z904,Z4911,Z904,Z904⟩,⟨Z1737,Z5459,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6528,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3647,(R Z7475 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,Z7618,(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5077 u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z2032 39),Z5774,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),Z6992,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R (R Z4220 u15 15) u79 79),Z7774,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1413,(R (R Z5233 u15 15) u79 79),Z1413,Z1413⟩,⟨(R (R u44 Z2263 44) u60 60),Z6192,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7202,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z569 44),Z4470,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1531 93),(R Z5340 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6350,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3454,Z7390,Z3454,Z3454⟩⟩,⟨⟨Z960,(R (R Z4931 u15 15) u79 79),Z960,Z960⟩,⟨(R Z1813 u103 103),Z5533,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6567 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3729,Z7495,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,Z7697,(R u65 Z127 65)⟩,⟨Z1304,Z5132,Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6048,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R Z7072 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z475,(R Z4254 u84 84),Z7809,Z475⟩,⟨Z1442,(R (R Z5253 u15 15) u79 79),Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R Z6234 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5368 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6396,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7419 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z1002 24),Z4953,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u68 Z1848 68),Z5592,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2734,Z6608,Z2734,Z2734⟩,⟨Z3773,Z7526,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7559,(R u65 Z19 65)⟩,⟨Z1141,Z5006,Z1141,Z1141⟩,⟨Z1945,Z5654,Z1945,Z1945⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z267,Z4164,(R Z7729 u64 64),Z267⟩,⟨Z1356,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1356,Z1356⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u124 Z3032 124),Z7125,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z507,Z4316,Z507,Z507⟩,⟨(R u93 Z1486 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z6292 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R Z7303 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z798 u8 8) u15 15),Z4672,(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5429,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R Z7453 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3902,(R Z7596 u64 64),(R u1 Z41 1)⟩,⟨Z1191,(R (R Z5061 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,⟨(R u56 Z2843 56),(R Z6941 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z290,(R (R Z4200 u15 15) u79 79),Z7757,Z290⟩,⟨Z1394,(R (R Z5216 u15 15) u79 79),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3096 124),(R Z7188 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z547,Z4368,Z547,Z547⟩,⟨(R u29 Z1503 29),(R Z5320 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),(R Z6330 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3382,(R Z7352 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z908,Z4916,Z908,Z908⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R Z7479 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4080,(R Z7626 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1212 24),(R Z5082 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5797,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2953,Z7003,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4230 u15 15) u79 79),Z7785,(R u1 Z420 1)⟩,⟨Z1418,(R (R Z5237 u15 15) u79 79),Z1418,Z1418⟩,⟨(R (R u44 Z2268 44) u60 60),Z6200,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3181 u64 64),Z7210,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z577,Z4519,Z577,Z577⟩,⟨(R u93 Z1535 93),(R Z5345 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z6364,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3469,(R Z7398 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z983 u84 84),(R Z4937 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5541,Z1818,Z1818⟩,⟨(R u56 Z2647 56),Z6578,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3735,Z7499,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4126 u84 84),Z7702,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1323,Z5142,Z1323,Z1323⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨Z2991,(R Z7078 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z486,(R Z4262 u84 84),(R Z7816 u64 64),Z486⟩,⟨(R u124 Z1449 124),(R (R Z5259 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),Z6242,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,Z7253,Z3258,Z3258⟩⟩,⟨⟨Z686,Z4588,Z686,Z686⟩,⟨(R Z1604 u79 79),(R Z5375 u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,(R Z7435 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u93 Z1076 93),Z4959,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨(R u56 Z2749 56),Z6616,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3797,Z7533,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7579,(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),Z5022,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z5666,Z1949,Z1949⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6684,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z273 u8 8),Z4183,Z7735,(R Z273 u8 8)⟩,⟨Z1360,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2194 44),Z6126,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3042,Z7133,Z3042,Z3042⟩⟩,⟨⟨Z511,Z4327,Z511,Z511⟩,⟨(R u93 Z1490 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6300 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z7314,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R Z7459 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4055 u15 15) u79 79),Z7601,(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R (R Z5066 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1987 39),Z5736,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6951,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z300,(R (R Z4206 u15 15) u79 79),(R Z7762 u64 64),Z300⟩,⟨Z1405,(R (R Z5222 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u44 Z2246 44),Z6170,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7193 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4395,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1507 29),(R Z5328 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2442 44),(R Z6340 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3417,Z7362,Z3417,Z3417⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4922 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3679,(R (R Z7485 u64 64) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R Z7631 u64 64),(R u1 Z103 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5093,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2067,Z5890,Z2067,Z2067⟩,⟨(R Z2972 u60 60),Z7027,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4235 u15 15) u79 79),(R Z7790 u64 64),(R u65 Z441 65)⟩,⟨Z1425,(R (R Z5242 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,Z7222,Z3198,Z3198⟩⟩,⟨⟨(R u68 Z593 68),Z4531,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1554 29),(R Z5354 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6372,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,(R Z7405 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z988,(R Z4941 u84 84),Z988,Z988⟩,⟨(R u44 Z1823 44),Z5550,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6586,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3756,Z7514,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4134,Z7707,(R u72 (R u68 Z180 68) 72)⟩,⟨Z1333,Z5156,Z1333,Z1333⟩,⟨(R u44 Z2152 44),Z6070,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3012,Z7085,Z3012,Z3012⟩⟩,⟨⟨Z492,(R Z4274 u84 84),(R Z7839 u64 64),Z492⟩,⟨(R u124 Z1458 124),(R (R Z5266 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7266,Z3263,Z3263⟩⟩,⟨⟨Z695,Z4602,Z695,Z695⟩,⟨Z1639,(R Z5381 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6418,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R Z7440 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1088 93),Z4970,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),Z5608,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,(R Z6628 u64 64),Z2769,Z2769⟩,⟨Z3829,(R Z7538 u64 64),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3849,Z7544,(R u1 Z7 1)⟩,⟨(R u24 Z1111 24),Z4982,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z5620,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6662,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z4148,Z7718,(R u65 Z221 65)⟩,⟨Z1345,Z5176,Z1345,Z1345⟩,⟨Z2179,Z6088,Z2179,Z2179⟩,⟨(R Z3023 u60 60),Z7093,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z499,(R Z4287 u84 84),Z499,Z499⟩,⟨(R u29 Z1472 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3297 124),(R Z7282 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4620,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5397 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3586,(R Z7445 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z7585,(R u65 Z29 65)⟩,⟨(R u24 Z1154 24),Z5037,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z5708,Z1966,Z1966⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6700 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z283,(R (R (R Z4191 u15 15) u79 79) u84 84),Z7742,Z283⟩,⟨Z1380,(R (R Z5208 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨(R u124 Z3082 124),Z7158,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z535 u15 15),Z4343,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 Z1495 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6312 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z7328,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4906,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5455,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R Z7466 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,Z7607,(R u65 Z66 65)⟩,⟨Z1200,(R Z5073 u84 84),Z1200,Z1200⟩,⟨(R u39 Z2002 39),Z5759,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6986,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z4215 u15 15) u79 79),Z7771,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1410,(R (R Z5228 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u44 Z2255 44),Z6180,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7199 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨(R u93 Z1528 93),(R Z5335 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6346 u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3430,Z7383,Z3430,Z3430⟩⟩,⟨⟨Z941,(R (R Z4927 u15 15) u79 79),Z941,Z941⟩,⟨Z1799,Z5502,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6560,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3710,Z7491,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4104,Z7693,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1292 93),Z5117,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6040,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z7063,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z462,(R (R Z4250 u15 15) u79 79),Z7804,Z462⟩,⟨(R Z1438 u60 60),(R (R Z5249 u15 15) u79 79),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7242,Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4551,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5364 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7415 u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z996 24),(R Z4947 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1832 44),Z5580,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),(R Z6599 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,Z7522,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3856,(R Z7556 u64 64),(R u1 Z12 1)⟩,⟨Z1138,Z5000,Z1138,Z1138⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R Z2784 u120 120),Z6674,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z244,Z4156,(R Z7726 u64 64),Z244⟩,⟨Z1353,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R Z6100 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3029 124),Z7118,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z503,(R Z4306 u84 84),Z503,Z503⟩,⟨(R u29 Z1483 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6278,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3306,(R Z7298 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z790,Z4666,Z790,Z790⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5407 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6444,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,(R Z7450 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z7591,(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5058 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6932 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4196 u15 15) u79 79),(R Z7747 u64 64),(R u72 Z287 72)⟩,⟨Z1390,(R (R Z5212 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7173 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z541,Z4362,Z541,Z541⟩,⟨Z1500,(R Z5316 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6318 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,Z7348,Z3375,Z3375⟩⟩,⟨⟨Z905,Z4912,Z905,Z905⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z6532 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3649,(R Z7476 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,Z7619,(R u65 Z70 65)⟩,⟨(R u24 Z1206 24),(R Z5078 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5777,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2934 113),Z6995,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z4226 u15 15) u79 79),Z7782,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1414,(R (R Z5234 u15 15) u79 79),Z1414,Z1414⟩,⟨(R (R u44 Z2265 44) u60 60),Z6194,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7204,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z571,Z4474,Z571,Z571⟩,⟨(R u93 Z1532 93),(R Z5341 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6352,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3455,(R Z7391 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z962,(R (R Z4932 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1814 u103 103),Z5535,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6568 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3730,Z7496,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4122 u15 15) u79 79),Z7699,(R u65 Z128 65)⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6050,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z7073 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,(R Z4256 u84 84),Z7810,Z478⟩,⟨(R u124 Z1443 124),(R (R Z5256 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),(R Z6236 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z7248,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z671,Z4583,Z671,Z671⟩,⟨(R u93 Z1590 93),(R Z5371 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R Z6400 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,(R Z7421 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z1004,Z4954,Z1004,Z1004⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨(R u56 Z2736 56),Z6610,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3774,Z7527,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7560 u64 64),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z5007,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z5656,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6681,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4168,Z7730,(R Z268 u8 8)⟩,⟨Z1357,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6116,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3033 124),Z7128,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z508,Z4318,Z508,Z508⟩,⟨(R u93 Z1487 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6294 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R Z7305 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z4676,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6498,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R Z7455 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4050,Z7597,(R u1 Z42 1)⟩,⟨Z1192,(R (R Z5062 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u39 Z1978 39),Z5723,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6944 u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z291,(R (R Z4202 u15 15) u79 79),(R Z7758 u64 64),Z291⟩,⟨Z1395,(R (R Z5217 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7189 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z548,Z4378,Z548,Z548⟩,⟨(R u29 Z1504 29),(R Z5322 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),(R Z6332 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,Z7353,Z3385,Z3385⟩⟩,⟨⟨Z926,Z4919,Z926,Z926⟩,⟨Z1760,Z5467,Z1760,Z1760⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3674,(R Z7481 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4083,Z7628,(R u1 Z100 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5083 u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 Z2042 56),Z5809,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,Z7004,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4231 u15 15) u79 79),(R Z7786 u64 64),(R u1 Z421 1)⟩,⟨Z1419,(R (R Z5238 u15 15) u79 79),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6202,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),Z7213,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u44 Z578 44),Z4520,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1536 93),(R Z5347 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2494 49),Z6366,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3470,(R Z7400 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z984 u84 84),(R Z4938 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R Z2652 u60 60),Z6580,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3738,(R Z7500 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R Z4128 u84 84),Z7703,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1327,Z5143,Z1327,Z1327⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨Z2992,(R Z7080 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z488,(R Z4266 u84 84),Z7833,Z488⟩,⟨Z1451,(R (R Z5261 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,Z7257,Z3259,Z3259⟩⟩,⟨⟨Z688,Z4595,Z688,Z688⟩,⟨Z1606,(R Z5376 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7436 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1077 93),Z4960,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u68 Z1857 68),Z5602,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2750 56),Z6618,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3799,Z7534,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,Z7580,(R u65 Z25 65)⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨Z1950,Z5670,Z1950,Z1950⟩,⟨(R u39 Z2804 39),(R Z6688 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u72 Z275 72),Z4184,Z7736,(R u72 Z275 72)⟩,⟨Z1368,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨(R u44 Z2197 44),Z6128,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,Z7137,Z3044,Z3044⟩⟩,⟨⟨Z512,Z4331,Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z6306 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R (R Z7460 u64 64) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4056 u15 15) u79 79),Z7602,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1196 u88 88),(R (R Z5067 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),Z5737,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2852 56),Z6954,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4207 u15 15) u79 79),Z7764,(R (R Z321 u8 8) u15 15)⟩,⟨Z1406,(R (R Z5223 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u44 Z2247 44),Z6172,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7194 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4396,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1508 29),(R Z5329 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 Z2453 44),(R Z6341 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3418,Z7364,Z3418,Z3418⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4923 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5488,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3680,(R Z7486 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,Z7688,(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5095,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),Z6030,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2973 124),Z7029,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4236 u15 15) u79 79),Z7792,(R u65 Z446 65)⟩,⟨Z1427,(R (R Z5245 u15 15) u79 79),Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6214,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7225,Z3205,Z3205⟩⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u29 Z1555 29),(R Z5356 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R Z7406 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z990 24),(R Z4942 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1824,Z5552,Z1824,Z1824⟩,⟨Z2681,Z6588,Z2681,Z2681⟩,⟨Z3758,Z7516,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4136,Z7708,(R u68 Z182 68)⟩,⟨Z1335,Z5158,Z1335,Z1335⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z3015,Z7086,Z3015,Z3015⟩⟩,⟨⟨Z495,(R Z4277 u84 84),Z7844,Z495⟩,⟨(R Z1460 u84 84),(R (R Z5267 u15 15) u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2331 45),Z6258,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3291 124),Z7270,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z696,Z4604,Z696,Z696⟩,⟨Z1645,(R Z5383 u84 84),Z1645,Z1645⟩,⟨Z2522,Z6420,Z2522,Z2522⟩,⟨Z3575,(R Z7441 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z1091,Z4973,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5610,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2770,Z6654,Z2770,Z2770⟩,⟨Z3830,Z7540,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R Z7545 u64 64),(R u1 Z8 1)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6664,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4151,Z7719,(R u65 Z226 65)⟩,⟨Z1347,Z5177,Z1347,Z1347⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨(R Z3024 u60 60),(R Z7094 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z500,(R Z4288 u84 84),Z500,Z500⟩,⟨(R u29 Z1473 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3300,Z7284,Z3300,Z3300⟩⟩,⟨⟨(R Z721 u80 80),Z4651,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5401 u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6434,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,(R Z7447 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7586,(R u65 Z30 65)⟩,⟨(R u24 Z1155 24),Z5041,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6704,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),(R (R (R Z4192 u15 15) u79 79) u84 84),Z7743,(R u72 Z284 72)⟩,⟨Z1382,(R (R Z5209 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2233,Z6138,Z2233,Z2233⟩,⟨(R u124 Z3083 124),(R Z7162 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z536,Z4344,Z536,Z536⟩,⟨(R u93 Z1496 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6313 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨Z883,Z4907,Z883,Z883⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨Z2574,Z6520,Z2574,Z2574⟩,⟨Z3644,(R (R Z7467 u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,Z7608,(R u65 Z67 65)⟩,⟨(R u24 Z1202 24),(R Z5074 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6987,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4216 u15 15) u79 79),Z7772,(R u72 Z383 72)⟩,⟨Z1411,(R (R Z5229 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u44 Z2257 44),Z6182,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7200 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z566,Z4452,Z566,Z566⟩,⟨(R u93 Z1529 93),(R Z5338 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6347 u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3451,Z7384,Z3451,Z3451⟩⟩,⟨⟨Z958,(R (R Z4928 u15 15) u79 79),Z958,Z958⟩,⟨Z1800,Z5526,Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,Z7695,(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),Z5121,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R Z6042 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),(R Z7068 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z471,(R (R Z4251 u15 15) u79 79),(R Z7807 u64 64),Z471⟩,⟨(R Z1439 u60 60),(R (R Z5251 u15 15) u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2319 109),Z6228,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7243,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4555,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5366 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6388,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7417 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z998,(R Z4950 u84 84),Z998,Z998⟩,⟨(R u44 Z1835 44),Z5587,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2726 113),(R Z6600 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3764,Z7523,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3857,Z7557,(R u1 Z16 1)⟩,⟨Z1139,Z5002,Z1139,Z1139⟩,⟨Z1940,Z5646,Z1940,Z1940⟩,⟨Z2785,Z6676,Z2785,Z2785⟩⟩,⟨⟨Z247,Z4162,Z7727,Z247⟩,⟨Z1354,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1354,Z1354⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3030 124),Z7120,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z504,(R Z4312 u84 84),Z504,Z504⟩,⟨(R u93 Z1484 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3309 124),(R Z7299 u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z793,Z4667,Z793,Z793⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5410 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6448 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,(R Z7451 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z7592,Z35⟩,⟨Z1186,(R (R Z5059 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R Z6936 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4198 u15 15) u79 79),Z7754,(R u72 Z288 72)⟩,⟨Z1391,(R (R Z5213 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z6150,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3091 124),Z7177,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z542,Z4364,Z542,Z542⟩,⟨(R u29 Z1501 29),(R Z5317 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6326 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3376,Z7349,Z3376,Z3376⟩⟩,⟨⟨Z906,Z4914,Z906,Z906⟩,⟨Z1750,Z5463,Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6534,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3651,(R Z7477 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5079 u84 84),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2035 39),Z5778,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2942,Z6996,Z2942,Z2942⟩⟩,⟨⟨Z406,(R (R Z4227 u15 15) u79 79),Z7783,Z406⟩,⟨Z1415,(R (R Z5235 u15 15) u79 79),Z1415,Z1415⟩,⟨(R (R u44 Z2266 44) u60 60),Z6196,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩,⟨⟨(R u44 Z572 44),Z4514,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1533 93),(R Z5342 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6360,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7394 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z979,(R (R Z4935 u15 15) u79 79),Z979,Z979⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨Z2626,Z6570,Z2626,Z2626⟩,⟨Z3732,Z7497,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4123 u15 15) u79 79),Z7700,(R u65 Z129 65)⟩,⟨Z1321,Z5138,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z7074 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z481,(R Z4258 u84 84),(R Z7811 u64 64),Z481⟩,⟨Z1445,(R (R Z5257 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z7249,Z3237,Z3237⟩⟩,⟨⟨Z682,Z4584,Z682,Z682⟩,⟨(R u93 Z1592 93),(R Z5372 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R (R Z7422 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1007 24),Z4955,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u68 Z1851 68),Z5598,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2742,Z6612,Z2742,Z2742⟩,⟨Z3793,(R Z7530 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7563 u64 64),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),Z5014,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,Z5657,Z1947,Z1947⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6682,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4170,(R Z7731 u64 64),(R Z269 u8 8)⟩,⟨Z1358,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z7131,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z509,Z4322,Z509,Z509⟩,⟨(R u93 Z1488 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R Z6296 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z7311,Z3323,Z3323⟩⟩,⟨⟨(R (R Z802 u8 8) u15 15),Z4691,(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R Z7456 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,Z7599,(R u1 Z43 1)⟩,⟨Z1193,(R (R Z5063 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u39 Z1983 39),Z5732,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2846 56),Z6948,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z293,(R (R Z4203 u15 15) u79 79),Z7759,Z293⟩,⟨Z1396,(R (R Z5220 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6164,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3100 124),(R Z7191 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z554,Z4382,Z554,Z554⟩,⟨(R u29 Z1505 29),(R Z5325 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6334 u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3412,Z7354,Z3412,Z3412⟩⟩,⟨⟨Z927,Z4920,Z927,Z927⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z6546,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3675,(R (R Z7482 u64 64) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R Z7629 u64 64),(R u1 Z101 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5091,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2044 56),Z5841,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2969 u60 60),(R Z7015 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4232 u15 15) u79 79),Z7787,(R u65 Z434 65)⟩,⟨Z1421,(R (R Z5240 u15 15) u79 79),Z1421,Z1421⟩,⟨(R u45 Z2303 45),Z6204,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,(R Z7214 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u44 Z581 44),Z4526,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1552,(R Z5352 u84 84),Z1552,Z1552⟩,⟨(R u49 Z2496 49),Z6368,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3471,(R Z7402 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z985 u84 84),(R Z4939 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1820 44),Z5544,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 Z2662 124),Z6582,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3739,Z7512,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4130,(R Z7704 u64 64),(R u68 Z176 68)⟩,⟨Z1328,Z5150,Z1328,Z1328⟩,⟨(R u44 Z2150 44),Z6066,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2997,Z7082,Z2997,Z2997⟩⟩,⟨⟨Z489,(R Z4270 u84 84),Z7835,Z489⟩,⟨(R u124 Z1452 124),(R (R Z5262 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7259,Z3260,Z3260⟩⟩,⟨⟨Z689,Z4596,Z689,Z689⟩,⟨(R u24 Z1623 24),(R Z5377 u84 84),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R Z7438 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1082 93),Z4964,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1860 68),Z5603,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2754,Z6620,Z2754,Z2754⟩,⟨Z3800,Z7535,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7582,(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),Z5027,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1961,Z5675,Z1961,Z1961⟩,⟨(R u39 Z2807 39),Z6692,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z276 72),Z4187,Z7737,(R u72 Z276 72)⟩,⟨Z1369,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨(R u44 Z2198 44),Z6130,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z7139,Z3051,Z3051⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨(R u93 Z1492 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z6308 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,(R Z7319 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4731,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3637,(R Z7462 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4058 u84 84),Z7603,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1197 u88 88),(R (R Z5068 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1998 39),Z5738,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6958 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4210 u15 15) u79 79),(R Z7765 u64 64),(R u72 Z329 72)⟩,⟨Z1407,(R (R Z5224 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u44 Z2249 44),(R Z6174 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7196 u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z562,Z4420,Z562,Z562⟩,⟨(R u29 Z1509 29),(R Z5330 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2459 u64 64),(R Z6342 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3422,Z7365,Z3422,Z3422⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4924 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1770 39),Z5492,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),Z6554,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3682,(R (R Z7487 u64 64) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4095,Z7689,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1281 93),Z5096,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z6032,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2975 124),Z7039,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4246 u15 15) u79 79),(R Z7793 u64 64),(R u65 Z447 65)⟩,⟨Z1430,(R (R Z5246 u15 15) u79 79),Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6216,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7238,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z599 68),Z4546,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1557 29),(R Z5357 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R Z7409 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z991,(R Z4943 u84 84),Z991,Z991⟩,⟨(R u44 Z1826 44),Z5553,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z6592,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3759,Z7517,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4138,Z7709,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1336,Z5163,Z1336,Z1336⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨Z3018,Z7087,Z3018,Z3018⟩⟩,⟨⟨Z496,(R Z4278 u84 84),(R Z7845 u64 64),Z496⟩,⟨(R u29 Z1468 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3293,Z7278,Z3293,Z3293⟩⟩,⟨⟨Z714,Z4615,Z714,Z714⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5385 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3581,(R Z7442 u80 80),Z3581,Z3581⟩⟩,⟨⟨Z1095,Z4978,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6656,Z2777,Z2777⟩,⟨Z3843,Z7541,Z3843,Z3843⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34802 ok34802)
