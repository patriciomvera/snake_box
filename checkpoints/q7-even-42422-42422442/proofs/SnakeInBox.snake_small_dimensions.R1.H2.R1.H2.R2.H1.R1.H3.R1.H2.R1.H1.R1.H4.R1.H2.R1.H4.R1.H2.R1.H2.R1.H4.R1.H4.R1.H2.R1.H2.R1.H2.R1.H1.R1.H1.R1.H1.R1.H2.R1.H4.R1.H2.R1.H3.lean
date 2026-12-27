import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s26454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567984533528) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 9371702679952213475356) (lf 1351843) (lf 1351843)) (node (lf 116561655931012) (lf 882790749182656534) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108541542600) (lf 8560118003799113007142) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 92918464454791) (lf 95668450983982) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 9371810767442782191646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16309182611) (lf 138004682096720) (lf 16309182611) (lf 16309182611)) (lf 69826975260759)) (node (node (lf 79724123619464) (lf 774704907478728732) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 7896071249239915102252) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905540248) (lf 118756651761676) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162383)) (node (node (lf 10671546503) (lf 86871619387416) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 116561655005256) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 140748495257636) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490139))) (node (node (node (lf 729663413244969092) (lf 85767007789084) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 125906229502117) (lf 7896071240443822080028) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 15570526312) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 972878680488017976) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793297612932) (lf 12080144436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 7895981175048344272936) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771093) (lf 8707529810309797806088) (lf 134704738771093) (lf 134704738771093)) (lf 1711431637323710524)) (node (node (lf 1220629) (lf 92368641032232) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 8707908115977032499214) (lf 2056415) (lf 2056415)) (lf 3408159)) (node (node (lf 10330573028832560988180) (lf 94568200896536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 698139315229851656) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 130855037943876) (lf 1990887) (lf 1990887)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 963857187447791646) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 7895963155152276619294) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906121) (lf 1044925283906158628) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 1071964470836330564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321394720907) (lf 116553870311491) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468943) (lf 7822284270745919422504) (lf 7449468943) (lf 7449468943)) (node (lf 14967054551) (lf 8707601867903835865096) (lf 14967054551) (lf 14967054551)) (lf 8658083905)) (node (node (lf 99516339658901) (lf 1144009972528431150) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986675349635222) (lf 9371909855430677545006) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241755165) (lf 1107966880113098772) (lf 6241755165) (lf 6241755165)) (lf 3277113)) (node (node (lf 972878684850651272) (lf 9371810764144247308312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341871) (lf 738675560435449868) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 129757942218856) (lf 15906709733) (lf 15906709733)) (lf 3539325))) (node (node (node (lf 1122439) (lf 864785697394393132) (lf 1122439) (lf 1122439)) (node (lf 3825541129) (lf 7822203200455068467230) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939109294114897932) (lf 107762542051396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 1153049056546455632) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997189164187654) (lf 15033172035) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 532527) (lf 9371954888128416448552) (lf 532527) (lf 532527)) (node (lf 48933972287513) (lf 9445615746041636225032) (lf 48933972287513) (lf 48933972287513)) (lf 3227907)) (node (node (lf 47830836387863) (lf 5829873772398985314328) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 9371954894725486215220) (lf 12416524441) (lf 12416524441)) (node (lf 15101321375) (lf 1062931982679932950) (lf 15101321375) (lf 15101321375)) (lf 3440973)) (node (node (lf 990895282651873420) (lf 6641539521041959993372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 972862741193359374) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 9002758795676143108132) (lf 7986798631) (lf 7986798631)) (lf 9664299075)))) (node (node (node (node (lf 286739) (lf 10200834072) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 774704902915325980) (lf 1351717) (lf 1351717)) (node (lf 1761481) (lf 1071941933532561430) (lf 1761481) (lf 1761481)) (node (lf 128108541313192) (lf 972868784883367974) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 84122371432581) (lf 11677319203) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 10603823134) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 1044953871208480856) (lf 48933972254741) (lf 48933972254741)) (lf 17114783987)) (node (node (lf 9731948680) (lf 900805697045331996) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593337364) (lf 109962706092076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761883) (lf 828739302619283468) (lf 761883) (lf 761883)) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 7084306412609045069848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 14227767372) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 130853024677926) (lf 140752589668568) (lf 140752589668568)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 10940022812) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 109961632350236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 15973179502) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 1098979471933440056) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1006739467) (lf 954868679756505152) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 7379481348182792060968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117540287063797563540) (lf 91268592222216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093889002892771967038)) (node (node (lf 46731190542357) (lf 1144006673993547816) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308695) (lf 7896071250339426730030) (lf 12819308695) (lf 12819308695)) (node (lf 1728667) (lf 107762072190996) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 101715094462601) (lf 783709903146827800) (lf 101715094462601) (lf 101715094462601)) (node (lf 499741) (lf 828747552714588168) (lf 499741) (lf 499741)) (node (lf 1990819) (lf 14496235600) (lf 1990819) (lf 1990819)) (lf 3211639))) (node (node (node (lf 13221666949) (lf 1144003926154002462) (lf 13221666949) (lf 13221666949)) (node (lf 3825541159) (lf 6420241643651337650206) (lf 3825541159) (lf 3825541159)) (node (lf 15772246155) (lf 828753601303609382) (lf 15772246155) (lf 15772246155)) (node (lf 909421) (lf 8560262135479863541828) (lf 909421) (lf 909421))) (node (node (lf 95117487743109) (lf 622627) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 9371810772940340330536) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 7969741112153366380552) (lf 16577650899) (lf 16577650899)) (lf 1056865)) (node (node (lf 117110136316053) (lf 954868683783176256) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 7896071253637961613364) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 9445777882225291624468) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 1302683) (lf 10201169944) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 85221547048972) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 140753058660456) (lf 16443613413) (lf 16443613413)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 94563100811308) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 9371729702649489375262) (lf 92919941079177) (lf 92919941079177)) (node (lf 1826959) (lf 1062957274601717828) (lf 1826959) (lf 1826959)) (node (lf 2007157) (lf 1099009158747635792) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365063) (lf 711652313672171544) (lf 87420906365063) (lf 87420906365063)) (node (lf 532521) (lf 7895990184446622285868) (lf 532521) (lf 532521)) (node (lf 119311441764505) (lf 1098953083654373384) (lf 119311441764505) (lf 119311441764505)) (lf 3449251)) (node (node (lf 87421443301523) (lf 6641530511643681980440) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288604825) (lf 963875879145537600) (lf 106115288604825) (lf 106115288604825)) (node (lf 2089183) (lf 8707908120375079010326) (lf 2089183) (lf 2089183)) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 7822131141761518780444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 9932333076) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831)) (lf 1179715)))) (node (node (node (node (lf 1204357) (lf 711654507528044572) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 7895990175650529263644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1761415) (lf 11141341222) (lf 1761415) (lf 1761415)) (node (lf 15906726091) (lf 1098969576328790054) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 900818886352986164) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 102762089264516544363790356) (lf 1130533264412213352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050111280365782)) (node (node (lf 3422740499) (lf 774706006990356510) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 11543347244) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765570287955020955674) (lf 9445705820233207054348) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408153)) (node (node (lf 48929945346069) (lf 9371702677753190219800) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 117661971955796) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 118759604551736) (lf 843843) (lf 843843)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 756694358199435294) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 17180917787) (lf 15638012101) (lf 15638012101)) (node (lf 15906668716) (lf 9445777902016500924472) (lf 15906668716) (lf 15906668716))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7084360464600666636328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834291348) (lf 118756383326216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445881521099734106334)) (node (node (lf 46732801187861) (lf 900814493138354220) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 954858784151928878) (lf 12013854871) (lf 12013854871)) (node (lf 6510321749) (lf 129752305074196) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 119307280490633) (lf 7379508360984463310872) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058221) (lf 972862740790706184) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 16375513168) (lf 7047258181) (lf 7047258181)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 810740296400142376) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 7822194193255813709854) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 972868789379727398) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 9003083072441500418116) (lf 7315726417) (lf 7315726417))) (node (node (lf 702640716170477700) (lf 1008922871206674499) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 954855485617045544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348821) (lf 7231952413996934955016) (lf 53332287348821) (lf 53332287348821)) (lf 141304358772929)) (node (node (lf 117110136283269) (lf 13422952520) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423310975000) (lf 9371846808334429126708) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523620447) (lf 127553416003606) (lf 8523620447) (lf 8523620447)) (lf 3522881)) (node (node (lf 10478164980977407000588) (lf 117657945423896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2089151) (lf 1071941932861472780) (lf 2089151) (lf 2089151)) (node (lf 16443547813) (lf 140753327095916) (lf 16443547813) (lf 16443547813)) (lf 85771571191836))) (node (node (node (lf 40134926082057) (lf 1008900880973979692) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 98966650126366) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436448841) (lf 1107993270875504708) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 9003083083436616695896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671497359) (lf 810731505474502680) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 7379508371979579588652) (lf 16308936883) (lf 16308936883)) (node (lf 123709622493385) (lf 9002983960264349253640) (lf 123709622493385) (lf 123709622493385)) (lf 3178761)) (node (node (lf 10671562903) (lf 9371648634557661675544) (lf 10671562903) (lf 10671562903)) (node (lf 516147) (lf 116561118134336) (lf 516147) (lf 516147)) (node (lf 106390194929471084095537232) (lf 101166076067876) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359063)) (node (node (lf 999903581552459926) (lf 9371657643955939688476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 828747553519894548) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 8707908128071660404772) (lf 2023655) (lf 2023655)) (lf 711652308504789016)))) (node (node (node (node (lf 1335431) (lf 810737553593761820) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 13154607172) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 9003056034351061729318) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 963869287243235380) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315234829) (lf 6641602578033813061672) (lf 7315234829) (lf 7315234829)) (node (lf 117112149942421) (lf 1108016360619688046) (lf 117112149942421) (lf 117112149942421)) (lf 8658002029)) (node (node (lf 12013723795) (lf 774711504548495400) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9371954890327439704108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 747675608838094862) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 31337759285257) (lf 7379472332187444281368) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 123159664394326) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 13153992772) (lf 1925349) (lf 1925349)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 864777994370547742) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 139648446742556) (lf 11745419399) (lf 11745419399)) (node (lf 15638012041) (lf 1130494776941264932) (lf 15638012041) (lf 15638012041)) (node (lf 69826438291503) (lf 9445831945212029468728) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42333143932933) (lf 963880277192015939) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468879) (lf 8264952085320225423400) (lf 3154468879) (lf 3154468879)) (node (lf 12617996333166656897046) (lf 135249057988616) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9408965512754617893054)) (node (node (lf 117108257235091) (lf 864786795630952494) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577257623) (lf 1144009971320061998) (lf 16577257623) (lf 16577257623)) (node (lf 6241820749) (lf 747678907372978196) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 972861642219094152) (lf 864774696439644184) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 698136016963354636) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 129756868477016) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 783720904101576748) (lf 2617434119) (lf 2617434119)) (node (lf 7046766629) (lf 9371720695450234617886) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 882806692436803640) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1056873) (lf 1098997064119550032) (lf 1056873) (lf 1056873))) (node (node (lf 774704907479523460) (lf 14362632278) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362461229) (lf 116559507521576) (lf 4362461229) (lf 4362461229)) (node (lf 53332287348761) (lf 7969876220142187741192) (lf 53332287348761) (lf 53332287348761)) (lf 141304291655872)) (node (node (lf 7822230218758660702340) (lf 1144030863249358932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 116560312827956) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 747680006884605974) (lf 8523603999) (lf 8523603999)) (lf 3375433)) (node (node (lf 103914386137229) (lf 139648178307096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 6789149506826970382372) (lf 7986815079) (lf 7986815079)) (lf 94567664214060))) (node (node (node (lf 79791760605869319544422404) (lf 810743601377476654) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 7822284265248361283614) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 138004279394384) (lf 14430150867) (lf 14430150867)) (node (lf 134706416484532) (lf 9445795942803289505896) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 11745222791) (lf 954846693550620696) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 1008925627905638600) (lf 9445777875628221857800) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293449)) (node (node (lf 14429659287) (lf 7084261376612771282968) (lf 14429659287) (lf 14429659287)) (node (lf 1548467) (lf 123158187999296) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450662480) (lf 127554355527716) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3359067)) (node (node (lf 303139) (lf 7822176177757792567324) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1044920335634071572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 8781713118765142343716) (lf 7047028777) (lf 7047028777)) (lf 783715955561054232))))) (node (node (node (node (node (lf 548869) (lf 954852741401444376) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 6420241642551826022428) (lf 1368227) (lf 1368227)) (node (lf 125357748953220) (lf 85222218137622) (lf 125357748953220) (lf 125357748953220)) (node (lf 128108541542568) (lf 9445561719338782097446) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 110510650499207) (lf 95662612439086) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936279962452104) (lf 109961766567966) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1089988771796639890) (lf 134150821412944) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69826975162455)) (node (node (lf 79724123619464) (lf 783712106733486108) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008925627771322520) (lf 129751768203276) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3211535)) (node (node (lf 118208171532423) (lf 9371657641756916432920) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 9371909869724328706120) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 11140726822) (lf 123709958095064) (lf 123709958095064)) (lf 3539291))) (node (node (node (lf 1089541) (lf 954852741669879836) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 8265006121918684200988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333810761) (lf 16846225512) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 1044936275599687736) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767399558) (lf 1144013272338382900) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 8264916056523206393896) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 82472499068936) (lf 121510330671253) (lf 121510330671253)) (lf 2089087)) (node (node (lf 15944596496403) (lf 954855489643642920) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416606375) (lf 9371756733043346669614) (lf 12416606375) (lf 12416606375)) (node (lf 1826971) (lf 82473304375316) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 10330573028832560971784) (lf 9371720692151699734552) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499765) (lf 10402988040) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 134153572876356) (lf 1892515) (lf 1892515)) (lf 3178869))) (node (node (node (lf 11074117765) (lf 1008893184392585246) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 8264898036627138740254) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296242312) (lf 1062939682415673380) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114718383) (lf 1098986069003206724) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743115) (lf 117653516156995) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 7896071247040891846696) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577667287) (lf 9002749773083725561864) (lf 16577667287) (lf 16577667287)) (lf 8658083937)) (node (node (lf 117108525703317) (lf 12080775220) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974287171734) (lf 123156980039726) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761885) (lf 1153002877057892372) (lf 761885) (lf 761885)) (lf 3359035)) (node (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 747682759690207244) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 130857453863016) (lf 16443580645) (lf 16443580645)) (lf 3359103))) (node (node (node (lf 10134610055) (lf 864785690951942188) (lf 10134610055) (lf 10134610055)) (node (lf 7046897705) (lf 7895990176750040891422) (lf 7046897705) (lf 7046897705)) (node (lf 1958091) (lf 138001863278660) (lf 1958091) (lf 1958091)) (node (lf 7852679219) (lf 1071986461069115472) (lf 7852679219) (lf 7852679219))) (node (node (lf 87420906365067) (lf 17046986878) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444841) (lf 139649252048936) (lf 4362444841) (lf 4362444841)) (node (lf 53332287234073) (lf 972852292208951304) (lf 53332287234073) (lf 53332287234073)) (lf 3260675)) (node (node (lf 47830836371475) (lf 6198808653873847435288) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703145) (lf 139650057355316) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 1098960780235767830) (lf 1827031) (lf 1827031)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 7084261378811794538524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 1044920335231418382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 9445480653445977653284) (lf 16040927463) (lf 16040927463)) (lf 123154966773827)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646727) (lf 11006148635) (lf 1646727) (lf 1646727)) (node (lf 128108407095464) (lf 1044926379995037734) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 92918464454789) (lf 11678277678) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 1071975468972752984) (lf 64327403610133) (lf 64327403610133)) (lf 140204310323415)) (node (node (lf 9731932296) (lf 85771571265564) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740197) (lf 954857684640301100) (lf 101716973740197) (lf 101716973740197)) (node (lf 778323) (lf 1062926485121794060) (lf 778323) (lf 778323)) (lf 3211543)) (node (node (lf 1253401) (lf 756688305382555672) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 14362001484) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 135251071254566) (lf 140752589652184) (lf 140752589652184)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 954848888547278876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098593321028) (lf 16846323828) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 130307833233580) (lf 1153022668267192376) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9597722763) (lf 963875879145463872) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 7895990182247599030312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884494345342271550)) (node (node (lf 46732801155093) (lf 783720902826508332) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416508055) (lf 8265006131814288850990) (lf 12416508055) (lf 12416508055)) (node (lf 1663131) (lf 9932767252) (lf 1663131) (lf 1663131)) (lf 3227941)) (node (node (lf 119307280507017) (lf 8264925054926368129048) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 882790748243132424) (lf 12953559221) (lf 12953559221)) (node (lf 1089999768121016482) (lf 15570108496) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 774711505823563816) (lf 13221798021) (lf 13221798021)) (node (lf 2751782921) (lf 6641602572536254922782) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 882796796832153638) (lf 44535388921925) (lf 44535388921925)) (node (lf 909417) (lf 8707836088069808390212) (lf 909417) (lf 909417))) (node (node (lf 95118293082253) (lf 1335372) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 8265042157312772997160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650839) (lf 8707610875103090622472) (lf 16577650839) (lf 16577650839)) (lf 1056833)) (node (node (lf 99516339626117) (lf 12886081600) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 8265006135112823734324) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160135106716) (lf 9003083046053221351444) (lf 123160135106716) (lf 123160135106716)) (lf 3375425)) (node (node (lf 1269907) (lf 1143997876692156440) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 972862741059141644) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 130857722298476) (lf 15906676933) (lf 15906676933)) (lf 3539327))) (node (node (node (lf 1237127) (lf 954857684640038947) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 7084360459103108497438) (lf 128104447402149) (lf 128104447402149)) (node (lf 1958031) (lf 1130533261996294212) (lf 1958031) (lf 1958031)) (node (lf 7852679253) (lf 1108016358136594512) (lf 7852679253) (lf 7852679253))) (node (node (lf 96216999387271) (lf 756688309945958424) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920812058490978322) (lf 95669054717996) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709622509769) (lf 1152996279988125704) (lf 123709622509769) (lf 123709622509769)) (lf 3482023)) (node (node (lf 10268893331) (lf 7084252369413516525592) (lf 10268893331) (lf 10268893331)) (node (lf 864792845361676440) (lf 1008911876090331200) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 9445777883324803252246) (lf 1826975) (lf 1826975)) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 7895918118056491204636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441906360) (lf 10403086356) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 8560262117887677497380) (lf 16577847527) (lf 16577847527)) (lf 734172511369134104)))) (node (node (node (node (lf 1335429) (lf 774704902311346204) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 95667980976156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126458200129670) (lf 12349300792) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906726059) (lf 8560262118987189125158) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 98961147322420) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234859) (lf 9371954882630858309662) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 1071984265065775208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089211)) (node (node (lf 10134659219) (lf 86871082893342) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 9530114062) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 31337759301641) (lf 6420241640352802766872) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 9371909876321398472788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 129754720993336) (lf 942147) (lf 942147)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 774708756708950046) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 117658213859356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490495625) (lf 17181139072) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 8781713129760258621496) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 7379508369780556333096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 9445881521099734106302)) (node (node (lf 83418980840614172431630340) (lf 94567664287788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577355943) (lf 963865983540887598) (lf 16577355943) (lf 16577355943)) (node (lf 6510321741) (lf 134150351650836) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 119309428007061) (lf 8264952076524132401176) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 1044920334828765192) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 16509747280) (lf 7047258149) (lf 7047258149)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 963862685005930536) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 7895981169550786134046) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 1044926383417786406) (lf 59928820162573) (lf 59928820162573)) (node (lf 893033) (lf 1044953867785797712) (lf 893033) (lf 893033))) (node (node (lf 774698310208405636) (lf 14228414548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 963862685006004264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603593) (lf 828737103596027912) (lf 48934106603593) (lf 48934106603593)) (lf 17249059040)) (node (node (lf 6641530511650192507012) (lf 116557896908876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937216536) (lf 954862082686812212) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510338079) (lf 129752439291926) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 10478164998020038606868) (lf 9371909843336049639448) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 1098963530625744908) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 135255903092846) (lf 15369543845) (lf 15369543845)) (lf 86871082819614))) (node (node (node (lf 9740061028098481635332) (lf 11543085091) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 9371756724247253647390) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223437) (lf 1153029267149291588) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 9445831962804215513176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745239183) (lf 864774701003046936) (lf 11745239183) (lf 11745239183)) (node (lf 1466515) (lf 810742496027377708) (lf 1466515) (lf 1466515)) (node (lf 123709622493337) (lf 9445705818034183798792) (lf 123709622493337) (lf 123709622493337)) (lf 3211529)) (node (node (lf 118208171548823) (lf 6198817661073102192664) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 8265105220901695832128) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 107763145932836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 999903581552459918) (lf 6346436651858344083484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 882790749048438804) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 8781695104366632828964) (lf 16577781927) (lf 16577781927)) (lf 774702701744513048)))) (node (node (node (node (lf 1204363) (lf 810733699330375708) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 98966515908636) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 1269840) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 9445777892120896274470) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 963869282075697204) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238057828838834188) (lf 7379472340983537303592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510599237781) (lf 8707502788712033533960) (lf 121510599237781) (lf 121510599237781)) (lf 1711438234930479196)) (node (node (lf 14161207443) (lf 783718703803252776) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 139649520484396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 882783597659455502) (lf 1810587) (lf 1810587)) (lf 3490077)) (node (node (lf 48929945329673) (lf 774702703892070424) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 139652339056726) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 118760409858116) (lf 1990885) (lf 1990885)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 900806791725080606) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 6346436652957855711262) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906181) (lf 828752501791981604) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718443) (lf 972885277557784644) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217805837) (lf 13422362659) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 98967321215016) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 140746616209416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105473)) (node (node (lf 99516339626131) (lf 95667175915566) (lf 99516339626131) (lf 99516339626131)) (node (lf 855785096216887446) (lf 116559910174766) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 761941) (lf 882786896194338836) (lf 761941) (lf 761941)) (lf 3195187)) (node (node (lf 972878684850667668) (lf 7896071238244798824472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592287) (lf 698139315498287116) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 134154915053656) (lf 7852564549) (lf 7852564549)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 810742494416699427) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 6641611579735509680158) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 101165472284728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 860241) (lf 1153040260453302352) (lf 860241) (lf 860241))) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (node (lf 385069) (lf 8265105207707556298792) (lf 385069) (lf 385069)) (node (lf 48934106505241) (lf 8560172030501967134728) (lf 48934106505241) (lf 48934106505241)) (lf 141304291655872)) (node (node (lf 7822230220957683957892) (lf 14362476630) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 117659824472116) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 828744800177422358) (lf 15101321431) (lf 15101321431)) (lf 3408201)) (node (node (lf 846763051944411276) (lf 6198817663272125448220) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8657575993) (lf 747682759824424974) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 7969741127546529169444) (lf 7047274535) (lf 7047274535)) (lf 95668451541038))) (node (node (node (lf 9740205152083657170950) (lf 864786796906020910) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 828755251310133384) (lf 7896071241543333707806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309199059) (lf 129752774836304) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 9003083094431732973676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11745353871) (lf 10201727000) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 98967589650476) (lf 64325255864371) (lf 64325255864371)) (node (lf 8265118743802991411352) (lf 8781713103371979554824) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3178765)) (node (node (lf 10671546515) (lf 711652309108768792) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 9371954901322555981888) (lf 1548459) (lf 1548459)) (node (lf 12987084341976316444752) (lf 129753378816036) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3391835)) (node (node (lf 319523) (lf 7895963154052764991516) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1071941933398343700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 9003083054849314373668) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810737553325326360))))) (node (node (node (node (node (lf 90119) (lf 954846689523949592) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 6641602571436743295004) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404100) (lf 1044920335768289302) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1049465172316979368) (lf 882796791798988838) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001325703) (lf 1008901984982138926) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 954849988058906654) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 138005084799056) (lf 1744981) (lf 1744981)) (lf 1684411689229664342)) (node (node (lf 79724123619464) (lf 810733704497758236) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 135249326424076) (lf 778333) (lf 778333)) (lf 3244303)) (node (node (lf 14429708439) (lf 6346436649659320827928) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 123158724870216) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 127554489745446) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3318163))) (node (node (node (lf 872488965) (lf 963856087936163868) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 105563585773596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852041) (lf 15838961772) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 1062950674377605176) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793767399556) (lf 1144013269854871604) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 675614716265152520) (lf 134704470204565) (lf 134704470204565)) (lf 14093889002893308969054)) (node (node (lf 29139004465171) (lf 963862688898400296) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405107) (lf 864786791067549742) (lf 16577405107) (lf 16577405107)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 84122774184073) (lf 7084333434206809341976) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094009373) (lf 738675560167014408) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 135253084520516) (lf 1990891) (lf 1990891)) (lf 3277173))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 1071946881670430756) (lf 1925323) (lf 1925323)) (node (lf 1144045712696983726) (lf 1107993268392165444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049483) (lf 123156241842252) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384919) (lf 7231871349203642138632) (lf 14564384919) (lf 14564384919)) (lf 8658083905)) (node (node (lf 99516071190661) (lf 1144013271063314484) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989973884518550) (lf 139649654702126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101305045) (lf 8707908119275567382548) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 253979) (lf 963853888912982040) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 828747552983023628) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 134155988795496) (lf 15638241477) (lf 15638241477)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 900814488306475052) (lf 11208351879) (lf 11208351879)) (node (lf 7046766601) (lf 8264925058224903012382) (lf 7046766601) (lf 7046766601)) (node (lf 1663119) (lf 972885282054144068) (lf 1663119) (lf 1663119)) (node (lf 16577896691) (lf 1099008059235991632) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387275) (lf 17046683715) (lf 96216999387275) (lf 96216999387275)) (node (lf 368681) (lf 7084333445201925619756) (lf 368681) (lf 368681)) (node (lf 123709622509781) (lf 1044909887320621064) (lf 123709622509781) (lf 123709622509781)) (lf 3326211)) (node (node (lf 47830836371463) (lf 6346382606463792283672) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288703129) (lf 109964048269376) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587351) (lf 1153003976569520150) (lf 17114587351) (lf 17114587351)) (lf 3490125)) (node (node (lf 10551816850382935736334) (lf 7379409283991684235292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 1071941932995690510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 8560118002699601379364) (lf 16577798375) (lf 16577798375)) (lf 1179683)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 7084333436405832597532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430052487) (lf 11007123492) (lf 14430052487) (lf 14430052487)) (node (lf 7449976939) (lf 1062940778772955174) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499205) (lf 11677491246) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1153040260453302299) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 1204243) (lf 10470162460) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 963864884029259820) (lf 103916265447589) (lf 103916265447589)) (node (lf 778315) (lf 1098955282677628940) (lf 778315) (lf 778315)) (lf 3277079)) (node (node (lf 13745439023113) (lf 8264898033328603856920) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 15033172044) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 140748629475366) (lf 843877) (lf 843877)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 1144003926019784732) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 10469605404) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 16510050422) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906717868) (lf 9445705844422462865464) (lf 15906717868) (lf 15906717868))) (node (node (lf 11476770955) (lf 1008911876090257472) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8264925063722461151272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 107761266884616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358953199)) (node (node (lf 29139004465157) (lf 810742500590780460) (lf 29139004465157) (lf 29139004465157)) (node (lf 16577405095) (lf 105564793733166) (lf 16577405095) (lf 16577405095)) (node (lf 9224371956932425629850) (lf 118757188632596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260709)) (node (node (lf 119309428007063) (lf 95667712540696) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 85221278613512) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 15838576720) (lf 1876069) (lf 1876069)) (lf 3342711))) (node (node (node (lf 1105927) (lf 783718705078321192) (lf 1105927) (lf 1105927)) (node (lf 7046766631) (lf 7084324430306089467934) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 91269867634726) (lf 44535388921869) (lf 44535388921869)) (node (lf 1056879) (lf 9002983993249698086980) (lf 1056879) (lf 1056879))) (node (node (lf 95118293049477) (lf 622659) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 109962437656616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 9002758780282980319240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8657838145)) (node (node (lf 117108525670533) (lf 1144019868133081152) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 105565196386356) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 10066984982) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 1044920335097200652) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 134156257230956) (lf 15906676901) (lf 15906676901)) (lf 1335363))) (node (node (node (lf 1368199) (lf 954857684640227372) (lf 1368199) (lf 1368199)) (node (lf 101716168335497) (lf 810734799445983262) (lf 101716168335497) (lf 101716168335497)) (node (lf 130856783528078) (lf 1071964473856475204) (lf 130856783528078) (lf 130856783528078)) (node (lf 7852433461) (lf 8707908156658962727000) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956871) (lf 774702708455473176) (lf 9731956871) (lf 9731956871)) (node (lf 1482931) (lf 9371729710346070769708) (lf 1482931) (lf 1482931)) (node (lf 123709622509721) (lf 8560262102494514708488) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)) (node (node (lf 118207768879251) (lf 702645109854011416) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 12885524544) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 8781713111068560949270) (lf 17114587295) (lf 17114587295)) (lf 3473749)) (node (node (lf 855771350710796430) (lf 8264852999531353325596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 738675560972320788) (lf 565315) (lf 565315)) (node (lf 1958119) (lf 8707836070477622345764) (lf 1958119) (lf 1958119)) (lf 702645109250031640)))) (node (node (node (node (lf 1138823) (lf 783715955829489692) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 9371729701549977747484) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 16845832248) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 9445705834526858215462) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 954862087988478004) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020201997) (lf 139648580960286) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 1071986464089030764) (lf 119311307530437) (lf 119311307530437)) (lf 2056435)) (node (node (lf 12013707411) (lf 10604380190) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 129751902421006) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 48929945346057) (lf 6641602569237720039448) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 135252279214136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260771))) (node (node (node (lf 4630683653) (lf 774706001822973982) (lf 4630683653) (lf 4630683653)) (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 15638143177) (lf 17181925504) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 9445795916415010439224) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 1144019866924638272) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 129751499767816) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099733975230)) (node (node (lf 86321931657363) (lf 11543904300) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819161239) (lf 1008901980485681198) (lf 12819161239) (lf 12819161239)) (node (lf 794717) (lf 135249863294996) (lf 794717) (lf 794717)) (lf 3309863)) (node (node (lf 119309428007049) (lf 98966247473176) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 1130533257969762312) (lf 12684992669) (lf 12684992669)) (node (lf 7852630117) (lf 17180917840) (lf 7852630117) (lf 7852630117)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 1008898686447255592) (lf 1543626759) (lf 1543626759)) (node (lf 3825541157) (lf 8264916051025648255006) (lf 3825541157) (lf 3825541157)) (node (lf 59928551661581) (lf 1062940781927301158) (lf 59928551661581) (lf 59928551661581)) (node (lf 1056877) (lf 1062968266563715152) (lf 1056877) (lf 1056877))) (node (node (lf 774704907479523466) (lf 14227767363) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 11274911784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603545) (lf 8707691939896383438856) (lf 48934106603545) (lf 48934106603545)) (lf 17249059008)) (node (node (lf 7822122132367603810436) (lf 1179724) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511056563710483300376) (lf 1008905279020564532) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8523604055) (lf 135249997512726) (lf 8523604055) (lf 8523604055)) (lf 3195205)) (node (node (lf 10478164998020038606860) (lf 123155503644696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325167) (lf 698140415144149006) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 135256305746036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 92369916657704))) (node (node (node (lf 9740205143286557491204) (lf 11544059948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128105521160357) (lf 7379562407478526738462) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 118757658394704) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 8781713156148537688168) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671480971) (lf 900803498022076440) (lf 10671480971) (lf 10671480971)) (node (lf 1990835) (lf 7822230229749414133804) (lf 1990835) (lf 1990835)) (node (lf 119311307448473) (lf 8707908112678497615880) (lf 119311307448473) (lf 119311307448473)) (lf 3227913)) (node (node (lf 10268893319) (lf 6346391613663047041048) (lf 10268893319) (lf 10268893319)) (node (lf 11584834534455200006170) (lf 117660629778496) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12987084341976450695256) (lf 11006509092) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3424599)) (node (node (lf 8191210140077751713934) (lf 6641584557038233780252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 85222083919892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892519) (lf 9003056033251550101540) (lf 1892519) (lf 1892519)) (lf 774708756306296856)))) (node (node (node (node (lf 1335435) (lf 864776894858919964) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 864776895462899740) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745221) (lf 2056272) (lf 57730333745221) (lf 57730333745221)) (node (lf 893005) (lf 8781713119864653971494) (lf 893005) (lf 893005))) (node (node (lf 7379382255801213173892) (lf 1008905279020490804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 774711499985092648) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771141) (lf 81372987424776) (lf 134704738771141) (lf 134704738771141)) (lf 1711438234930348092)) (node (node (lf 14161436819) (lf 810740301567524904) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 7896017207143898185774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 972855590743834638) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 48932092846101) (lf 7895981166252251250712) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 139653010145376) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 127556503011396) (lf 1876131) (lf 1876131)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 86866519416862) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502109321) (lf 882795697320525860) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 1044942872669454404) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887652997285959254020) (lf 13422362691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154436111) (lf 9371756729744811786280) (lf 3154436111) (lf 3154436111)) (node (lf 12618104419557713788950) (lf 7231862342004387381256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1056895)) (node (node (lf 117108525670547) (lf 954858788178526254) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287270054) (lf 9371900848231422787630) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241820701) (lf 1062930883168305172) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 8265006119719660945432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 698140415009931276) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 135254426697816) (lf 7852564517) (lf 7852564517)) (lf 3473789))) (node (node (node (lf 10134560903) (lf 810742501865848876) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999397) (lf 7084333437505344225310) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 972878684984377400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1056849) (lf 1062977062656868432) (lf 1056849) (lf 1056849))) (node (node (lf 25840603750411) (lf 1144031961552699459) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362461225) (lf 9371909852132142661672) (lf 4362461225) (lf 4362461225)) (node (lf 53332287332425) (lf 8707745983091911983112) (lf 53332287332425) (lf 53332287332425)) (lf 17248813248)) (node (node (lf 7822230220957885309060) (lf 15033565280) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526441) (lf 9371909858729212428340) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 882787995705966614) (lf 1843423) (lf 1843423)) (lf 3424585)) (node (node (lf 990878240020267148) (lf 6346391615862070296604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 882790748645785614) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986864231) (lf 8560036937906308562980) (lf 7986864231) (lf 7986864231)) (lf 105562780491840))) (node (node (node (lf 9740205152083657170948) (lf 900815593925050414) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1044936279962468516) (lf 8265006123018195828766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 138004547862608) (lf 14295916691) (lf 14295916691)) (lf 134705476960436)) (node (node (lf 6420178585566483398790) (lf 1143997877900525592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 864785691555921964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905638552) (lf 9003074032256896827400) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195149)) (node (node (lf 118208171532435) (lf 7895918115857467949080) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 139650862661696) (lf 1548443) (lf 1548443)) (node (lf 141302345490649) (lf 134151425392676) (lf 141302345490649) (lf 141302345490649)) (lf 3440987)) (node (node (lf 352291) (lf 8264898035527627112476) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 10403102742) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 9445831934216913190948) (lf 128108608430249) (lf 128108608430249)) (lf 810731500307120152))))) (node (node (node (node (node (lf 155655) (lf 963853888912908312) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 125358554259588) (lf 1130533258909286422) (lf 125358554259588) (lf 125358554259588)) (node (lf 1049465172316979368) (lf 8560172046994641551398) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187370119) (lf 1008901980485607470) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 963857187447865374) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 138005219033168) (lf 64327403610181) (lf 64327403610181)) (lf 140204310421719)) (node (node (lf 9731948684) (lf 864776900026302492) (lf 9731948684) (lf 9731948684)) (node (lf 93089501971846011145191444) (lf 900814488574951468) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761931) (lf 7969732107153134878732) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 14429642887) (lf 6641584554839210524696) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 139651399532616) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 129753513033766) (lf 140752589668572) (lf 140752589668572)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 1008892084880957468) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 9371810766343270563868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 16846258284) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906717924) (lf 1071957873766563896) (lf 15906717924) (lf 15906717924))) (node (node (lf 1138699) (lf 105558217089088) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 9371720700947792756776) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093889002893308837950)) (node (node (lf 29139004497941) (lf 11275468840) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308711) (lf 7822284274044454305838) (lf 12819308711) (lf 12819308711)) (node (lf 2056403) (lf 101165002326036) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 119307280507029) (lf 7379481339386699038744) (lf 119307280507029) (lf 119307280507029)) (node (lf 499757) (lf 747682759421771784) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 140750642741316) (lf 1925283) (lf 1925283)) (lf 3162487))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 9371702681051725103134) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663115) (lf 1098968479434702884) (lf 1663115) (lf 1663115)) (node (lf 7449976913) (lf 1153029265336959044) (lf 7449976913) (lf 7449976913))) (node (node (lf 86321394720901) (lf 123151745384515) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 105564391079976) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415255) (lf 747672310303211528) (lf 135804250415255) (lf 135804250415255)) (lf 70927023611969)) (node (node (lf 117108257235077) (lf 105562780565568) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 864790089602433076) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 9003056024455457079316) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 1286299) (lf 1008889885857775640) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 882790748511567884) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 135255500439656) (lf 15638241445) (lf 15638241445)) (lf 3408255))) (node (node (node (lf 1171591) (lf 94568939356204) (lf 1171591) (lf 1171591)) (node (lf 57728185999369) (lf 95668115193886) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040681615) (lf 1044942876092203076) (lf 16040681615) (lf 16040681615)) (node (lf 9224480056519836713138) (lf 1153051255569743952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 702645114417414168) (lf 9731956875) (lf 9731956875)) (node (lf 532525) (lf 783720898263105580) (lf 532525) (lf 532525)) (node (lf 119311441764553) (lf 1062924286098538504) (lf 119311441764553) (lf 119311441764553)) (lf 3416479)) (node (node (lf 10256777027746147745798) (lf 6420169582758764707864) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973658265) (lf 954868679756578880) (lf 101716973658265) (lf 101716973658265)) (node (lf 14967038111) (lf 9002983967960930648086) (lf 14967038111) (lf 14967038111)) (lf 3375445)) (node (node (lf 10551960965571011592206) (lf 711654508132024348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922748) (lf 1130534357884059662) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908967) (lf 8707691955289546227748) (lf 1908967) (lf 1908967)) (lf 1335440)))) (node (node (node (node (lf 1138821) (lf 1143997876692082712) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 783712102170083356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1892567) (lf 16845668388) (lf 1892567) (lf 1892567)) (node (lf 16040960235) (lf 1071947978161913894) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 864790088998453300) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 9371909846634584522782) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632900) (lf 1153059507812696152) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783959)) (node (node (lf 1543675923) (lf 1144000076923781148) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1008900880974053420) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 8707836057283482812428) (lf 680011) (lf 680011)) (lf 3326231)) (node (node (lf 31337759301653) (lf 92369177608216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 17046683724) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 12348686392) (lf 827459) (lf 827459)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 1144000075715338268) (lf 2483134469) (lf 2483134469)) (node (lf 10846892702916925472774) (lf 1144000075715411996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564270277) (lf 16846340214) (lf 14564270277) (lf 14564270277)) (node (lf 130307833233580) (lf 8707908139066776682552) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 9371729708147047514152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002017000365523092) (lf 9127460872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358887615)) (node (node (lf 46731190509573) (lf 864785696119324716) (lf 46731190509573) (lf 46731190509573)) (node (lf 16577405079) (lf 109962840309806) (lf 16577405079) (lf 16577405079)) (node (lf 1810525) (lf 127553281785876) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 101715094446217) (lf 9371729699350954491928) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 137997836746760) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 15972810832) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 810740295393411107) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 774706002426953758) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 137999850012710) (lf 59928820162629) (lf 59928820162629)) (node (lf 909393) (lf 9445777908613570691140) (lf 909393) (lf 909393))) (node (node (lf 6346382602072256233604) (lf 139646433067075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 9371846801737359360040) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 9445480638052814864392) (lf 1777753) (lf 1777753)) (lf 8657838145)) (node (node (lf 117110136348821) (lf 109960827076680) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 118757322850326) (lf 6510338135) (lf 6510338135)) (lf 3506497)) (node (node (lf 1286173) (lf 9371900836136794882072) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 1062934733606715404) (lf 1564831) (lf 1564831)) (node (lf 16443547845) (lf 135255768875116) (lf 16443547845) (lf 16443547845)) (lf 89620399390744))) (node (node (node (lf 1122313) (lf 1008900885470511148) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 8264952079822667284510) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395977) (lf 1098986071620747332) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 9445777919608686968920) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938927759) (lf 783709907710230552) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 119311441666201) (lf 8707836055084459556872) (lf 119311441666201) (lf 119311441666201)) (lf 3547567)) (node (node (lf 87421443301511) (lf 85772107743256) (lf 87421443301511) (lf 87421443301511)) (node (lf 499739) (lf 7896161332227578953792) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 999886538786652302) (lf 86871887822876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 747682760227078164) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 9445705833427346587684) (lf 16040911015) (lf 16040911015)) (lf 734173610880778264)))) (node (node (node (node (lf 1204359) (lf 783712101566103580) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 810733699934355484) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 13153894427) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772246187) (lf 8707908129171172032550) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 954862082686738484) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315234853) (lf 6420241649148895789096) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530389) (lf 1099009161364930670) (lf 119311307530389) (lf 119311307530389)) (lf 2056427)) (node (node (lf 14161191059) (lf 1144001176435408926) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 135249460641806) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 48932092846103) (lf 7084324427007554584600) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575925) (lf 139652204838996) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 140749837434936) (lf 1892581) (lf 1892581)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 810734798842003486) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 123155772080156) (lf 11342766215) (lf 11342766215)) (node (lf 14564270217) (lf 747687708499165220) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324271) (lf 9445804923614265196600) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143932939) (lf 954873077803057219) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154468903) (lf 7896017203845363302440) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315822162) (lf 130851011411976) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9445881521099197104318)) (node (node (lf 99516071190675) (lf 1144008873016803372) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577454247) (lf 11677564974) (lf 16577454247) (lf 16577454247)) (node (lf 6510321693) (lf 140747421515796) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 828746454143238280) (lf 9371756720948718764056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 127557845188696) (lf 7315693637) (lf 7315693637)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 11275624488) (lf 2617368583) (lf 2617368583)) (node (lf 2751766537) (lf 94568603549726) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 1071947981182058534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893009) (lf 1071975465952673872) (lf 893009) (lf 893009))) (node (node (lf 774704907278172292) (lf 1144030862041055299) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485289) (lf 1144006672785178664) (lf 3154485289) (lf 3154485289)) (node (lf 53332287348809) (lf 882780299124572168) (lf 53332287348809) (lf 53332287348809)) (lf 141304291655872)) (node (node (lf 7822230220957885309074) (lf 14228258900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 12080218164) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 140747555733526) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 85837127663780156267462668) (lf 9371954879332323426328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 10403037198) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 140753863966836) (lf 7449944167) (lf 7449944167)) (lf 94568939913260))) (node (node (node (lf 9740205152082650513412) (lf 11543273516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104447385737) (lf 864777994974527518) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 127553751547984) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 9003074085033454960744) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222795) (lf 83572548010008) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 7896017206044386557996) (lf 16308920467) (lf 16308920467)) (node (lf 123709622395033) (lf 9003056017858387312648) (lf 123709622395033) (lf 123709622395033)) (lf 3260681)) (node (node (lf 118207768879239) (lf 6420178589958019465240) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 9371909865326282195008) (lf 1564861) (lf 1564861)) (node (lf 12987084341976450695248) (lf 118758262374436) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3539287)) (node (node (lf 1335331) (lf 7084306414808068325404) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 972862741596012564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 9445777891021384646692) (lf 1908841) (lf 1908841)) (lf 783709901133471768)))) (node (node (node (node (lf 1335443) (lf 900805692213452828) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7822284264148849655836) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 14496235547) (lf 48933166948361) (lf 48933166948361)) (node (lf 892973) (lf 882806687403638840) (lf 892973) (lf 892973))) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7822194198753371848744) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 666607517010395144) (lf 119311307415701) (lf 119311307415701)) (lf 1711438234393477180)) (node (node (lf 7748434236364146507923) (lf 900812294115098664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1071934784022380558) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 48932092846089) (lf 8264916047727113371672) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 698134917183275016) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 129755526299716) (lf 1925351) (lf 1925351)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 954849988058832926) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 6641584558137745408030) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 972867689868099620) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 1062957271447371844) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 1144024264971190339) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449468967) (lf 864783492532666408) (lf 7449468967) (lf 7449468967)) (node (lf 14564384979) (lf 7969732104954111623176) (lf 14564384979) (lf 14564384979)) (lf 8658083937)) (node (node (lf 86321931657349) (lf 11678122030) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974287270038) (lf 117659421818926) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 761933) (lf 1098959680724140052) (lf 761933) (lf 761933)) (lf 3211577)) (node (node (lf 972878684850667656) (lf 105563317338136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228243487) (lf 10403020812) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 140751984918616) (lf 6778560549) (lf 6778560549)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 810742495423397932) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 783713201681711134) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 1071957876786708536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577380159482921549904) (lf 1071984262045827152) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 25840603750407) (lf 15033720928) (lf 25840603750407) (lf 25840603750407)) (node (lf 385065) (lf 123156577386536) (lf 385065) (lf 385065)) (node (lf 53332287332377) (lf 9002893888271801679880) (lf 53332287332377) (lf 53332287332377)) (lf 3162371)) (node (node (lf 1237015) (lf 17046831230) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 123157382692916) (lf 12953526425) (lf 12953526425)) (node (lf 17114603743) (lf 972859988790345750) (lf 17114603743) (lf 17114603743)) (lf 3375437)) (node (node (lf 990895282651873428) (lf 6420178592157042720796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728441) (lf 85221681266702) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 8707610890496253411364) (lf 7449927719) (lf 7449927719)) (lf 109960827043907))) (node (node (node (lf 84122371432583) (lf 900815587818102830) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 105563719991326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 130852286480464) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 79724190736521) (lf 756690508969213980) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 977398781112287384) (lf 9395896332) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244301)) (node (node (lf 14429642899) (lf 8264852997332330070040) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 13422395464) (lf 2056381) (lf 2056381)) (node (lf 141302345474265) (lf 135250937036836) (lf 141302345474265) (lf 141302345474265)) (lf 3473755)) (node (node (lf 417827) (lf 92369446043676) (lf 417827) (lf 417827)) (node (lf 125358554284229) (lf 738675561106538518) (lf 125358554284229) (lf 125358554284229)) (node (lf 128108474212521) (lf 7231952430489609371686) (lf 128108474212521) (lf 128108474212521)) (lf 900803493190197272))))))
set_option maxRecDepth 524288 in
private def p26454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15240ac42ad855a0dec15945178a2e11b27e3c5cf08053f1615383929f8703cc0834fc1886e130c7b44f978b963e5a755c3cd1d553efe17c81588e6f1d2439b4fbb86460e4a2f5c5eb1f753ef601f843d1ed91da61e781ec89471ee43b4449989461262161c1fb058608c21fcc3ed07f108ce0fd82329f771ab43484fb98b923b5a7dbc027033601e207bc0f700413de60fd8f789f6b176c7be4fb3815e14b27d8c60f0c4d3c163218f049f5b1d5403c4f0b835e3eb23d4cf2d00e51e76035879c8f27125c296446988d214b2265c06b0996104a387c5511e15177626e89cc8013177430686850f521eb43d987490f261c3c2ca800902cd1c063d887009f5f06c47d6c03b01413dfe2e28f7e9f57029c0704fa98abe161a7bfc49f1efd1d0e3e2874306e93e2e2f38f8a9f4f0ec418f4f7d83f6092c7be45818aba16027d2c5c11d913e8e01d809c9f430f2c74341a5834a0282258c4a10a0512b6256851509613e7e2e187b69f3b15240ee4f9b87120b2a7ccc3c506760de41f04f8d8bd209c421fc43f1f191c263d887089f2f0114201479d8bce10d43ce4f958b4600827c9c5c1008a3e4621884029f1717147c54efd8bca10d477e43378ad21ae2199c333066e0e4a3d1c6850f461e9e3d887a69f1f179c2188f8d8b8a181a03ec01b01ad01ee03d800100f93e2e21886009f130fb401583f89eeb3dd43134f8781e60422794c7170e411d5679487549f0b07640ad4f8380563dca7c0c1fb0bc208ca7bfc049087610127bec2bd04613dee1eb856d03e13de615f82309eef18a47bac5a50ce93dce1f685bb090e0fe2790c4331e413dc62748f6f88f213323c2c503081213f237cc7850df13db60d58f6b80ba02827b4c5f106870184209434186820e041a14f47807203fc7a34f678b86181a789c1f91e2501660fd80588f570f2c75e47058f561c123cec4c508251c36006818880b3176c02c823286431e74386431d86420de418e4f658a8a156c2c144ab828615242554f638aba161a76dc3d51db53d8636686c115c136467b08d27033636427b0c199033e34b27afcdd71b020c1469b4f5d8402010c1114f5b936a0d3c5a6467d8cda28c233cc54509e2160a318c67d0b3619e2316c6310b3218b239cc7bd0f421ce27acc5d30455126624c852c9eaf02ac0674f558cca19da7a9c3cd06753d462d480209e9f044c0c44f4d8b2e16643224f4b822605627a4c5630a593d1e05580d29e8b1a4c36b4f43827a3d0a2c5c3c71dbd16262c585130b111d1e1ba87530e8d12962e784070a9212947404f438a923a020f9c3d303e507860e381e09e830f1c3224f3f8ac2160a79ec1cd038e034223dc47b0ccd3cee102828900413ce6743836902a53cde1e383e09e6b03b408447a58f3a1e92799c2ed07253c3e0d58f0e9e630df41c782a89e5f080c2f785aa9e5b1cc43784f2b80ee1ca63948f298f661bca793c28705953c962478f238f761dae3d7876a9e4300fc2024f1f8ade1b723dbc5e30c05084e0fc8ecb04251b9e3db86e70f1215d278ec39b07b90fde1f683f69e373c6c6c282411af13c6e12c824d1add083e0fc820e9e330fb42d8841907ed3c5e37f872a9e2b15742c14f1385fe16cc019821081b316c420e85fa81ab035400780d89d370f3c74d4f118d26159434786b488c30e9c312869e88b71e343c7874e83e307240f843eb88b6141c23043e98a6213742b8415d8d7a2e720abc15700220572052c3eb06ee0fa2051c0a5001a028a787c05d01453c3602484009e1715dc784c6a91e0f1f0c3c347138f5e1c4a782c3d50d713c0e2e283fe9e03171c13586049dff16cc10746b387a21aca77ec4c308253bee2e186029df30bd41c94ef785da0cf277aceed0e7d3bce00d81888d731a4c35c47418f3a1d02778c201009600825f3c5cb07fd2f965f38be50a593bbe2e9804b08051d5e3c287569ddb1ecc3944ee7822a0e4a059c1cd01651c7e773871e9dd718cc1684ee9876a077a773c7c50f0d3b960a6813d00413b8e09c814700413b8607d8edf850e0b420efc54903bd3b76767857683e715ac0e480fb03e53b6e34985690c861ada76cc3af07cd1bfe3d586fe9d9b071c76647078f3a1c1a76bc6650ce93b563d987549da71e1c3b8c7c50ee13b4638b87889d9f3a4c3c447758ee21f143da46e98dd21dd2766c3af03c13b2e3ab87850e5d1ace34986b29d93183c3144ec78e7a1ebc3dd4ec5850e0b32305c5e50c01182630485970c153b0e37687be8f3f02d430d8eb88dd71bac3cf4ead874a3ab2760c7c30f693afe1d683e09d7b0d9474242d5868a0e2416a4ebb840a081c1c94eb9850e0aba75bcea507b93ad63a687178f721c5a759c2151d630ec415444bb88ee12ea757c1210cd212aa756c5430c3e1a7a755c2ed1d530a1c1d883929d4f070c2a181d29d4b3a4c3a64ea3876605047404ea183c207741d981589d3f0d840df4e9d8a861a7274dc1c902e207c23a8c7270e631ec439846ef8dde1d4274cc11300413a5e0e481f29d2b11e42554e938f721eda748c74b1d1f1f1438f4e8d8f921c8e3c787228f871f143e14e8b816a0aba744c3e106f20cf2743c3631d0b0eac1f0471b87620aaa376c6ed0e353a0e49a80bb12a9077e0e3814303bd3a060e381de9cff070c29b839b03a539f60e28553077607a22bdc09b038115e62bd85050af1) (q (ReplayFast.packedGroup 6 0x44161d1866d0d39440e1ae83e0a1c30ed406581db026a04fc03f80951e76438287bc0c921ed440614380f30c860f5416850ff8d76162287ec215062d43ee2f48600a1f318d435450f78186008287ac0e7016543ce10a827aa1e30bb418d50ef8b12160c2af86d4880b172c20250ed8e761efa875c2370675429e8538456a1d306cc2c2430987460c2434e50e3876a438a873c47d023d439611c80eb0595438e2a390a4a1c3032c0ed82af055204fc86fc5cd045143761d485430c361a7a86dc215063143661d690b4a1af103c2d550d58cd20c6a869c4ed1e2943460a4831aa19f13cc78a50cd80ca00822d2c59b0b49432e3df87650ae10c4e1898630a193158474d50ad87a642b2863ce8d03d53b1e09381d286133b1c18450c5863e430e1c482aaa1830f841c182aaa17f0f2c36883e6a17b053c74050bb9dde129a85cc73b0f9142de3b5848ea16b0f1c1f350b3878e0b42858c5471fd1147628e84a6a153156c854505da0ba115a857c39f0a7202ec09881d6a15b03bc6ee50ab86d20292854c4e50b09429e3a487bea14b032c0f047118e2e1c42851c2a921430a2c313509f80923ed284ec5c90cee16962d286269d0b0f141ab8e8489431284318509b82be19fc19f5099846a0b2a84bc35d0c1142562e38224a127151c76650918a8e0782847c3c506be0f92846c5bf2089422e2e3803d044d3f8621c8fe0a113013c03950878332410c394807aa10b00dc82a8ecb1ee53a660318e98a1073cac822508180523cac2d9507f8086042a7f8c48d1fe1405e0329016a0fb01047c2815b1d763bfa77ac027083e3bd283dc043044d419e17f820c8ba7174c833507984ae16f418280730e52084282dc04720b5176e2df85daa0ef159c74b5075821203527c2c0411f090c5602385d1062a08a2839c773096d41c602284008b6716cc822506f8ba6012c203506d878a3af2835c02520d3013c03b506780961012832c4c1097e14b2396c72d0421418e0cf807aa0c3127c786505f8b7e3bd282ec7630ef1409613590249f2317147c8446988ca11a27bcc5df1ef1416e13a85c7061e08a282ac30120a941662e18600a0af16fc1fb50558b7a08427edc5bf1fb5414e176833e8e5b1cb40995051882a409a827c43b0c0d41362f384350c0d412e2f48606a09317d411e504780be028237dc6df0df602fa822c02f052a083a821c03505fe0842820c76b0ef540fe2e88228a07b0bb41e6833ea077144c266503987623ae281bc5c7206b10e42f38606a06705b408f50318b8e089a7a4c4791e9140be28e85829e2709e40504ef589120fe21aac2ff1e263bd41aa502d8bc61802815c295126940a601e82aca04f16fc1078ecb07f140962f485c7047a08a47558226a0470e0c15750218ba6089a80fc03d04453efe2b581f08e5b1c1c39645db806e0fe410884851f7d08c62ed825304613ffe01a8ffea03b17d4079823ca037256c4ae901989a2255a80bc2c90f611e4e24d8792a02b0d7c1f042a18542184c1475013878a0f8a808c5750dc61e22807c2ed062d40362f9823ca0171474292846ca013047c01050078cb635d2802c59f0c4d0a3e056828ea0070f241f350018bc63ff27ffc48907e93ff62e086029ff70f441c94ff98e2e39fa7fbc37b03c13fd62ae86789fe71cc40fd4f1980623c627f8c5bb07f13fbe15e82309fdb1d0400546e18dc203827f5c5e50c0d3fa61d78e809fcf0f240f64fe584e2017c04f4de5840600826ecc2f3023d1ee63dc8de5049a3762370c7050dc13f8e2cb84029fc301843c14fdf807e3f627eec56d03e90b561e682d49fb711441fb4fd98b8a100a280c55d0a013f5e02b82bd0bb608c27eac5ed082535de6bc84231aed37ce32d864f1be53c662288f189f6b172c2014f7d879a0cf277fc0c100413a863e38e931d5937762b08e968f8b151c0ee47b984c609246ee47b39e2a157428b47b18bde08f23d7c4ff0a021e862a28f628f2f15ac1eb8e968f2b1c1c005478f83120f3c2b58e968f1b17d420947838bce104a3c0c1c71d411da60e487688eff013c7da475380a63df21fdc1f91dfd074e0e181d283cb07140f241eb838a07aa106c1f9041908460fc821083ab070c0ea41d78386075a0e8c1c303a10fd61f683f4845f0fb41fd41e9838a07a20f3c1c503cd07ee0fd822e846307ec11847258ea61c9238ec7530e391cee3c7873a8ecb1e3c3c647498f1e1d92372c7490dc91d8e3d087628ebb1ebc3ae473d8f5e1cf2371c7b90dc50dd63dc83748e8b1f143a242eb8f660baa37ec7b30df91b7e3d886de8b2b1e5c2ca477d8f2a1652288c7830a211dee3be85108ef31dfc28847458ef2144239dc7810a211b8e3bd851086eb1d141ba42eb8e760baa005c6e300151b86370800a8dbf1b7c00546e58dca002a7bbc5c91eed3f4e2d286289f3b071c7ce4fd18a8e3cfa7e7c4e51ec93d661008f5888f71a5423d4f1384ba3c4a7e6c3c71d7d3c062f48f00823f072c08f46678d2a199a147c205051d1ac634986b08d6b1a4c35a46b78d261ada11ec2030479076e0e381da83bb071c0ee41e3838e078a115c201045508a61008228844b080411242278402089a30cc6970c31088e100822283df07240f741f5839207d20f6c1c903d93a761d48e9c9e0b15a478244cb8be2132a788c3d11e213f2e1c4838306793f260b480208567) (ReplayFast.packedGroup 6 0x72430282cd181211b2825c64f18c1325e626841b18951ea602987a91ef1181600285c1071e072c1be81cd0c1e18ac30282a9042e45fa5d9c6df000a17041c781cb06fa073462b8bb31927183c31582a90402008410b9000976700942f381cb039a324c1008021008e2ecc02980770de61bc476a87311ef231fc6368bfb08a23fc47ff8c97191610d482c4c93804a324c6268c4b186e42347c1cecb1fb5324e012805300ee1bcc3788eed0e623de4622908d18d9315e36f85e7000a10c43954bb3989a193c62b46df81b20e3c0e5837d039a2f345d98c7718a6092c3278c931f06319c77882a9188209fc14a86df12313e0e3278c9300a6092c0128451083601dc37986f11daa1cc41fb858d0ea63e0a822c10112350c3e0e581c7008e0c3c0d98152a06300940158bc6a00f0df41c283e0927324e4497c2e105b624ba49cc92b05ce24e278bc25704c230ea05fcf17017d3ee612b908c9f0711ac5f1479b84d6180a06cc0050f36183c06c838f03960df40e68c430b963bc464cc2a90c5d310e64c8421188532665d6841917551e6e06c879b0c962eda604c10b01f91e6e21385b281b31e6c06c80050b9a3ec45ffc65b0b65175e7ca8c008b67192c63f40d99746036460685b304ca4204325804f191611ac5f045b384ca16cc840864b0e5e013c02886f900f6062c7ca8c0908d62f522d8c2590b65036606c85d7183216c43cdc65b179116c62d881cd03963bc480345d9804a01ec03b819f032a014c61d8bff065630da2d8c2650b66192c39786f90bb1036600285d704ca326437986f91daa1e6c2d880d89933175c132864b0bb3196c5e48c7f20d6461a2ebc65b175916c62ec85d70b62196c5d6802b1f060fe42428c830b923ee47d88c989e5f183c7974f95839607247a8c4c5031117ee2ec85fa98d30e3c1be8f770c62087c1544bcf839607347a84ad1849e067c03c4867839607347ca47d989122b42395c5c10c011bfe2e2843b209507e62288932800b0014612412380a20634039400586fa0e3c1578867000a2e8c091803f18320a648c44123973e00fc01e8bcf22f100165df8c6910ce40c412b85b9208a1cbc37c872b0dfe1c9c0fc829900de008c1be838f055e001403981230dbf11ac08241238046071c49989010fb2114c8bd80b700921b7c0918bf4800b001402780bf08a6461a8c4c4551621461e2358bdea06331a414c837d071e0abc0e581cd20623bc48bcd17b162140c614c806f206145ce1fb875500ed40c6235837d071e0abc0828d7508a624ca6f2c199031a30ec1958bfe992b154c8aa4c698c9230a262ac5e90479310e2138c6090cf460c634837d071e0abc0e58385039a219c6f282cc90cf2f3c0e581cd22ea310c4338c95057e379462a4867a2ea219c0e581cd08a631fc15f8de51899310e8ba81cb039a2f4415f8de517852f3e6219173179d310e14a829918852f965f282c1057a315a5f2c52b0a46146c2948bdb057e2f92634d183070a0df41c782af22ee11ac1658c69039607348bc90310041461662582bd17b945e65e18bb917820af414b9174a06331a414c837d071e0abc63491772062212c2ce886722f245ea818d1772061460e0e581cd22fd40c611f9183178609041268bc120622f328c1c1cb039a0a64433917b08a63bc462682411ae946067968076a2ff0804010517d87760f72433c1cb039a219c010517ba2f6114c2278bc6a2f72f2422a8c60974b2e941208257174d2e9661b824b174931ee63d8259049a30da63dcc410482314a634c37d071e0abc8bb81cb039a2f3c62a80210402167462182950482212c63d8c6922f3100c219843104fd31ee1be838f055e08046218bcf052a31ec4335177839607346f24c7b88a231ea8bac1cb039a21640105173852e2f028b8c16103cd45be05d81d4a2db08d41b08280a2d705241b381bca2d3081410182ca8163152405880ab0a5a0dfc0f041838a6e3b1a0bec17d030600828b3c551038614dc37144e788f2139c2545165851a0b428b1c3cf0ace06140f851618a9e15445bb467b8b42165c33d515f879e05c40f6515d8ace05cc0f7515b8ace05cc0f85159879e06040f651578a4a147c266515583d6454e38f8574a27713a489d51518aa2154c540514f816a036c08350ed8d9643b28a6c53b0cda1a847918492a2970204084449388ee135424951498ad21ad28a3c141063945166608df104a6377a8a1c0950215143e1b0823704f5112e287844b09210b4e32182cf85a60e0c167514182863e72892c3b3224944fe32186d888c314cc8658460a27b08d41a050eda1da1a7a895c68f225544ee0a184a8a27308d47e5cfcb059944de2e3822aa26b151c751512f87961b44897513387960f82898c47f023d43a601d809e87cb151c1d78e8107961b442af90e907c944be1d5836507c9443688687baa25b18d4894512b82f20cfa894c3c30ab21aa2893c55f0b0944960a081daa1ab048486a5123878e3af2857c3a5215e19b438e87c12221448629f869ea23f151c78a51198a8e446288ec3ab07c9446e1d590b4a2331b447d44eeb81b63baa112c5cd0449445e1d5908e85fb0bf40eb51158a8e3d8a854c5452151117622e850d0ae1444e11a82cca223189429f86a0a21f14fc230510d8ed6124a87ac44721e9442e11c8f52a2130ef43535015878a4052883c0f30595))) (q (q (ReplayFast.packedGroup 6 0x1cb62de83050e59269e4d3906a9537092c15e81932112269e79681fa93331d44107494f871e0df40e381cd01a2035402182aa9263072c0e6820300da0082496c5bf006e3cac107492b848a01da48cc55903d5242663f8f79189924062a183a90d3d1f6674883dc8faf01b482447959d0624323a0cc21049a3042315c24b04ca314a0fcc52b0a4611b206cc7950265024e01b85bf134e4232002c0d9000a1f5c498809303f231dc138900083f303643eb8203039607343ec809317921f5c49881f901b2080c5548c61000a183c28d838f06fa071c29482a9133235d412c8741153a00ec48c8a9b07e618ac54f85c9095d07e606c87d70406024c1c781cb06fa07341368269055226640108d7518b60df41c5803b01162fd418b82ff1259024e06c87d704062aa41c781cb06fa071c1c581cd177e253c138826d04d20aa4010803b0116024c0478317121207e420c892b17e624044768127125907e66338c41052a07e24d3cecb07ed253e32d80050fae03641018aa9126240045df838f03960df40e68c6708a2008401e82a918820a545884931929e24c45e6864b17a124c606c87d7129e24c413489a706fa0e3c154826904062aa40e581c7039a0084045809312122e7c0fc841915e124c64a78931134f31fc3258c76926303643eb8203039607343ec80d90fae253c4d3820315520e3c1be8385055241241688931173e03cc0fc4b9fa09631b24d3c605134e2662578c2951881269e49882951be5253e06c87d7000a170413885e9129d26665e482951ae924ae4cc8bc6910304ac8a6484b981a095460947d781b200141c7837d070a212c15488810fae0b34495823f18f6170481a494f8872181a495c92b134e2efa495c92b22e91f5e23587d691031f5c2358c11057e30a23ebc37d071e212c1548c1b01b200144a7888117ca3e9463d89b1052a2a5c2d8872f0eae1f5c78c91848faf172c01f8aa90fae1d0404c8402952f2f8c15e8c52936330dc15e8bd89103253c1c2838f05960df442582a9038e26c442c8815017622024d8cc1b129e0e141c782cb06fa212c15480d9000a072c0e68aa9136200845788c7b12560a5461e8419188124ae495808b152d2bc62958523140d2aa60e581cd007e00824d8c94f070a0e3c165837d10960aa406c80050a56072c0e38523039a00844d88c7b140f3e9423649b1923224240458aa8929f0e3c1be884b0552306c002852b0a4611b47d289318cb62f32484c94f121202ec49849198126023447f8921017624624d3c2951819266614a8c3c909707340e5820101b21f6601e80208e83072c0e6884b0041181601e918282a303cc08240d981b2054461045f588363e0c7dc41518c0a00141c7837d0b820544307900104d632622ecc26f2001054600285c10c0a17d40a8826f0c05054600285c10c0a17d40a884150c010d4e1a98c65083631d21a9c41f084a31820a8cba70bb210d428d8353039a072c30282030042008c00285290e822f145e38bcb04c2418c3798ed51ee62f4c634909d02a212a23a0cba70bb210d41a980050b8218142fa874118c2316c63a826120c61bcc7768fb90f3635d23a0cba70bb210d41a981cd0396181410180210e82193c63647418e82193c645474188a2008c3278c5f04c2418c3798ed51fb63ffc622804717f51bde154862c8bb32e9c291852b08da18142ec826b175a098460945d9871e0df41548b090bb22efa1a9c0050b8207340e5860504060084295838f06fa148c1c58ef108620124154878d08da2e9c3ec8b9f17520c5c1a984cb037a26c44cc85d9852a35d43278c4486a73c5c5d6837d07160c5c3c685230a52133411a81791362266414a8c3f0bb22fb461d86f71bca1d044d382d906a526660e38a0715e226640938bf7033e2fc24d8c37d07160c5c5e08bbb178a066417f89b0975b41245d5c0f3123d2ea6291852904de0cac5d0cfeb09992e7e2fa8b3104de413a3ecc60506fa0e3c0e681cb1de20aa45d384310f1a12cc10180210092008c3ec8bc917822eec212825717961e745de8051021e063409189958de21c240b347d98a4614ac218846d0f1a07340e5820300420124778802306fa0e2c3ec8d7517ea0a545d08c7503362e7c195831718b60bfc0bc8994973f095c60181230de63bb48338b9f1f1d2e8612b85f50f3a300c028818d024641e43798c831dda3d9c8338b9f84de316a3ecc4310f1a07340e5820300420124778837d071610943ec904904de0c5c5988c3f17ee317414a819905fe26540bc81bc96630e141c58efd0f3a0cfa3ecc1cd03963bc4079864f2056311236fc79d068918165988bb3175a2e7c36f85e7000a17040e5851b0a5207345d4860f176e080477880211756011c302862b08a22e8421a8217176212a43ec4bb7800a1b7c5d4860f0b820e3c1be8c9897532ecc5d3cbad0c9e2eda598cbb3174e2eb45cf86df000a17041c781cb070a146c29481cd047e09245d28ba91de2416c8268bab174212a45d88451091240041668bb7057e2cc25d9c0050dbe17040e5851b0a5207345d9823f049609845d28bc3189a3124778905b209a312c2548bef18a21144244810b12a52ece36f80050b820e3c0e5837d039a2ecc5e180531812315c81880770de21cc47bc8c9317a130265d98bc90836315c5e34bb397661b7c2f384150a560e3c2918385039a) (ReplayFast.packedGroup 6 0x42f25e2c24d1fad2f0e1e48ddc97830ebc0ef41f58ad607d2291c5cd0a452efe0259020977b09dc845478d80da1e325ddc04b1eb12ee62b68e9a97670f0c74787c317652ede1e4915a976715645cf81e90cfe057c2664bb18a6611cc2bb4bad8a8245ba5d4ce8103c202ac7724ba7829a078a5d2c5590f6a3a3c3e181eb17430b048944b9f87861a9a598c3a90a861c5c74981d321aa3a72554c53b02520ea40e94a97846a3d4a0fac3d301f607d2264c5f10992104a503c0cb224926c636e8eda934f153c29b8574830b06143b4499587060ddc15549318766077a06cc0a9005a0362491c55702c207a2484c5530d8615dc38787870c663a3c2c580db03d521f62b5886781e23a5a3bfc5751e0e1a9a3bcc3cd213118ae2b683d70d6918160b883cf067517ae1c48379042a0aaa2edc2cd05a202ac86645d98762430c18c45d78a8607522d9c215050514ae1eb8fdc8a47010c152822a88171724797440586de1de203ec04103b201f47c2423180a608c21c5ced51dda176a1a9c4391fbd0c3e01b85bf07f108b60e581cd0b6508462e48f7480f70c141084023804601ec5d1412386d209ea03dc12300f607e602d8ba680f7309403d81f900c210545cf81cb0a46146c0e680051f2e160c4988021183630641c2838f0596105c5f08c51057a11d444241f982462e7c30281cb039a01840fc802117ae0e14101916910fa0af460841f9973e072c0e6809900420e141019169109a304415e8bd682472aa45cf8f3c80f701ec0308437173e24c44338413098a3f041c58385068901ee0118ba2809b00dc2df820e8047008c20a8c25009a179c395402380f6008c0268605184a24c47c9830f045a101460c8931039a072c0108201024600ac03b86f10e623de423581f88247048c625422d804624c41168053009e2f6a116c385004624c41c782cb039a072c187802104022f3c03d804d184a3e4c302822d06a62f746258c3d18c20af4014887d00ee102432e86f118e61cc42f58fef0bc231c21a9c605004624c41008123005601dc3788731038e073406b8291125a26c40fd4123838e07340918c36861f013461285e70b82102c300422d83f2193c6308909005646020fcc1c7039a31146368123861e24b203dcc25009a14ac291800500ce01ec7988a0680f7008c002804d126201ac033807b07160e1419d407b984a09d480081f880b309ac3a04023801a0014026805900463bf43ce838b070a08b41a2402380a6179c0218041008a008c009800d184a1704302835300f6048c5f68077125a1bc414887311ef23e945fd4123808a0d4c02980430046181461280770de61bc476a87311ef2048c77a8c3f191624b41488fa48247010c61285bf188a17047d8407b86a6014c3028c2517e630f463285d71f6e1ea483c86f118da31bc398860f0b56199463885e10ea611ac5ee4059984a01340068005008601646088123008a008c302862b0bb2248c0cd807b0de63b54776877f18b2417c61d477f801a0014022804100860df41c583170a52146c2548023184a1dfc61e8ff1213a311a3bfc605184a1dfc833905505223ddc637492398ca30fc62e891d8b7e421a3bfc5bf20851766294851b001a0014022804109521814612838f038e0e1413785d90fae0b4480e892311fe04a409888eb06b62472315c00d000a01045f54123801a17043158b3080b30034002804500b2325c026800d000a010c0208045004630942e0860508360d4c5fa8d750f3a18ac2df8c0318b6048c39490428c5709bc8264059801a0014020804517e601642ebc19b0bae319202cc00d000a01140208bf3009a1054011860506a61e0c259879d18020144091810f132901360378c25009a016420a8f97188630822ebc18b031a175a2d9c2010086008202ccc21009a30940e381cd0cb616cc011802900b116ce2d9865b17fe3134029860508d62f7c8c0877e8b671814498804d0086196c03781c70c561bcc77685b308d635d41fd829120e918ae03b862b08d616ca315c04f17bd10160298c10861f0a4406b405981ae0a946ba404d800a01bc302806d00ce013413f8105124d0136037800500da18ac140806700d601340068059061e2f8c2138bde861f10540378605184a0c3c2138c430852300c5e48c4d080a31d401282bd093e3fcc5fa86f102450c3e5e68c0518a62a5c63b8025084a3fcc64486f1061e048c5fc405980ce01b4026860500b22f345f18c53152e269a02cc06700d601b4026860517422f6c5ea8bb9004a016403b4ba180da18145d086f10e623f5c6084ba1a0d62efa02cc6f10e620162578c6c91dba1a7a315c00500ce01b403786050c562a5c57880670816041448f4af1884e313415e8bde8c570e140028067071e01b4165806f20891816612823f0c0a2e843158af10e8201b400246058bce181411f8741000a170420586068e83010c3a046058c0a2e9411f85e91ff9040e0208102974318145d14af1981a097c610484b82f206ea3a0c5cd054a089a302caf11822017c3a0860510952bc63a0824918251d06291852915e206d40d480610e820cb4266878d0406072c0e6809100411d0657881a9036a08fc29185290e82170421c8ba11fc12e9e07f800495e32bc45cfc00d00720012578c06115e208fc0509177087231ea578c23f0b9a089c1528aa980c2001254fc7551f6d)) (q (ReplayFast.packedGroup 6 0xeb41e3907497e7455c5f9518386922de25d3c549076a03345d351818cda2e528bfc24719c941e61e690789767158c5d9517b873a1a7a8bcc3f3091d320e1e682350786156454b8c830679400e1d79002961f1874587517786061c828bac5cd0c4d45c61e590c6a2df1c5c5f0514d8c360ab2183c3a1024e0c1c5f0513b8ad216ac601863f0d7144ae35d90d89d1b08d41e68e8c8a2f144c28b4ec5846a0f3476251218902199a888cc010d51441674787c318e90c26336853b02560c22352c6330d49440e36990d8a1f30f1488150eb87462fea870d05f1d862f3a600c3a91801436e1a5871117c130063e387cb0606300286bc201040609f286ac5970c8943361e490c7875a0f9a861c68f1e0942f60b081a09bcb0f446f243e3878a0d741f150a58bce16aa84ec379067d0b5611a82d4858f08d43bc82cf07120b1a64bc3c30ab20f1c11a835d213a429439186bb0f920f8c1bc837b067a325c16650a5879a08d41ae909d0e461f245cf91290cfe18cc7e5509d86ba0f0c2ac891903d2036c0af909ba1361de2626c1e702be44f454b86ad1899426e1c48a9686070ea4181509985e62a5a846c35d0149422e06d87788dcb049409686e4a10f0aa483dc5cd20f5420e11c82caa103010c2e38228a0f700f411450799d1e1f0c63d838918e941d6143879f0f8e1c8463a506b8b86180c2d08676a0cf171c15646478c8e1a7a7b8c1790ac63dc2181c7171d263a9c1818e9ca0bf0e8429e813103a51e7e1d485430e2e3a4c3cf4c75878631d282bc5970ced1e7e2eb879f0d3d1cf638b81d2860f1c6439e8306a09f170c33b504d878e0f8a825c7bf0dda2f82350c54307521a842eb5049808640fa7cac04300820c5a320cf950e9518f631e8640a08b00340aa50438ab20f0c0f449198786246281cc739007a0c5a763cec713a940d636b8d96a0630eac79b502b8b8e170c18e42c78d5a0b1a7efc20504060b3207bc0f71fbd409e2b286b89f930ecc602814f1f914086894901d878615648634739862e1744113429b8e720a6a7ffc5cd0c510b1e163833c9fe717043018ff18b3e18a27f7c18102f600827efc2cf22ca08e40104fdd8d962de27edccb31952091c6534fd7973a1b045bc4c8b8766052c64544938cd20484249444588da111486b48c5918a00827e4c5d120f60c5a63dc55907863a3c3e18c7a8ba30c5c2e8831a9f730f3c19e4ee1879e3b825ffc2ed17fd3ec601d81549f2b1f0c5cf4ec98b9a3b227c9cea51d392f4e2278bd29d3715ac74d4f7587923af2350c71d0d4109461288f7519551c4675a83dc83471c440d14f858a7a3e127c7c53d07363e1609481d29f0705d48854ddd9bba2de2641c67f02be320a7bac265049638027b9c24919893d661d48ea69e8b1b4c0524c7f8786156463f91289d1b0f0c7464ccf999e093467c4c71875231c279ec2ed067530f61d48c3c8d431f043504f3181a20aa2795c1f100c63a5a78cc3b1029603340ed4f178cea0c6277ec7b70c06179435c460587120aa2007c05b013e003c07e426784ce096c1278d6e84cf32a41218ca684a3099c128824f1965099e6c28267195117ce0b88605067e17cc11e806503d93bc61d8821f02960c5a746c28705963b1406d86331d1a24622ecc2210bb13bae02f900c9d1b3a348944ee1830243aa76ec5550b793aa61e98ea88977135425d4ecb82be07c2763cb8509c22e52602c54918093a0e29f84530d3d30f67538e9d024230f26f9c39d0d39379634786b89bbb27541a78ade99333d1461a4c978cfe18cc3554c93842a0ab230cc4450c761862645c21b062d32260d681f099072e7c63fce8d03d131ee5cf909b03d131de1038c3e98eb44a4775891898e73b0c2eb4c719d261c5c2a185d70d3e02d430d90389883190c6204c6f8d2e0a2c1c94c6d82de3f22634c16921cd319e10a861b0cd21762255c4e908f212aa632c5430d3d03e61df81ea81ef03e407b4c6183960bbc7544c5d8a860ea462e81d298bf133c0df4c5d9d863a7262dc0690479316626a8b9498af19d418d4c538276052c0104c518cea0c72626c38905992efe18e8bbf0959253e30d894e94cb0ee41dd8a64989705f40f8433787a20cda624c0b50bad311e1c4837b0631311609b802098870bc43334b0f8c3e2c3a620c3d51dc130fe1778020987b19a418f4c038d1a300a61dc045088530a674081e10082034a610c21504fd30661e886b698270f5476f42b185620c7a608c3931d760a2c2d54c0d808a101a604c61d1ba11e9635d8eda86170c2c1c9456d8ada0f5c35c477d8cde1e943be4c05829e078a320c6410b55300e34485aa975315245d44c018dde0f725ffc3cf07252f1e1d98bc697f718748904bf9850e1c6a158c38905612fde3128d0297eb0ecc7404bf38ac611b25f8c25721052fbe50390e0953700cc83c47a984961ea2283c053153502c60e380b08897141c2254ad180a62b422fdc5cf07fd16f61e090f88b5f16bc2fd407b8b7a01ea2fac0290be92fb61e8912a91030e8c440450f810a143a5f2c47922752f8e2ab917097c30e847634bdf8762436a5eec03320cd2f6e036901c97b300bc7ed4bd7806e409a5eac0571fdd0bae0ff82ea975b0e945d64b9f8ab22e7a2ebc3a90bad2f4e01b905697a301ac7ca4bcf8a7644125e6c0351fe12f2e1d3911097930ed48524bc78a92) (ReplayFast.packedGroup 6 0x4302793c3c71e4d16162a385848b7316e4917525fa3ee3a1a163c3d1058d343e14a8d0ea4bb15942964213806e084a92dc3d31d2d3b0e7618f58a1fb0bb41d890fca4b3155c1dd81e8a3d30d6c8f4437583fa07fc1ba52578a86429c4804b3187560bb41ab8b30a4ab1c643b58490a4a70eac1f35251877a0f72927c3a90e2e3a4c74185d69d873b0c480524d8cd2492e0908c5c9f7702d4639cc73120130ee01c8c3a864f0c9c7dd49f98256049c4fc4ab5956a27d40948986a493017c785522180a200a40c9825b00f100c602992210eaa00c2923c3af216949161d3861f0a6a1a7a6d1c3af1751024e2288092806316dc0184d299b4634a42438d329b47122c2448da2a47b16e491e52438a8a160a920c2591845435630790d50c4d48fe56f85f917090fe601b83f8a47b0a5c12a820e9d6f0ea475b8900a14b15bc3694c1d9922196c60e4f61a14a19447b08c26a46717b42d546518ca2308a7b6c061086e3f040508f6d036a0cfa328c651183945d630e861f16213d8634b9174806300c49194ac99ec22b220d6c1ad09fd2b2656486bf158948ee3728594a473194c63e52378d2a1a4c2f884c30d2132063258c80a14b08042e38fad8d2e1a548524f899f5a3e2291ac02500ed48ce22a83f6a4630dfc1c3869307c21b520fdc2bd00ae07ea917c297041d341e14b8d068b9f173c74a522d88e61874578522b875e076a914cfdb04be094c6b741038076040a913c6350e1d48961d3861f15e1488e2b083c903e1084e2df8212a0930c4482441a580ba00ec0d25221804a4882495c029125548861258076a37346e48844f078aa61b0c2bb8f07173d462e1d7918aa33b46748744213842608ba90fc05f0479411600b904498970f246254e958a8a139474a4f299eb23ca40f4521d97c23ca4491521b86ca3af490cc0a507961b4a868c2ed06b6434290bc3ad202944365e7866d221948561d081d2a243019462a509986c24262634c13918d101ee019807a83070e840c1438f85ee44821bec38f0046186c1be82aea42700a46ba4909878624222edcfdf0bb543b61ce90ec95e314d45784f7387363dca705c2590482382a908c551152927ee4b184d913f5483e07881088bb3170c2ec4ba587722e92784c5511e1215d2906c4c5240133b690680d699b3336420c8ceca41b006c0aa520b874a0752904c015001a035a903ca57175a27ba7b9c71103a90bbe09b82ee9bff14d42ba4cd19ee637fc1258cd09ee709847b952058aa2154c2a78a8e880f173c20349178aa2154c48b52038776248a745cb310bae0e247454f1d87763c72900c06b082547fe1e283e0a3fb097c1228e0a85630ac420051fb8b2e104a8fcc3a503a546e68dc87c8a3ef0e041bb8318a3eb090412b8cc6a3e308048f851d9877a1c3a602c3b31809242e8ec895088f714dc299890a85e30bc423d4bff83922ffa8f9c39b03a947c610282aaa3df186c01142ef88fe0bba8f6cbad0e3a1f0488751eb8a6614c44a951e982f23cf2685c297052a342a8f3ceef07fe3c342e7831ca3cb47842004937926e250416c894c8563012c15851e3973613445cb477f8aa21dfa8f0c3b3029601140ed4cc9876631dc18d83190402314a65fd1e11992090465f51e184ae092c6ed51df82be0c328eec3bf0619473e10091cea3b725442378954a3b3138c47d51d79f2a035a819c2ed07a20cea339c59d0b4e18ba177c2ef206519c6339831888f719c423d515380ca454a6b8c5690ada0f5c26581f098230ec4608426784ce32ac12b8d70a3ab0ddc35c51d38f12474638b8b6d160a2eb451251cf840609ea8e6c7171759454e2b4900d22a543161d890c4a397045c23451c99d2645ea606c5cb1819454e1e886b8988b00ec62280a0a01306bc0d49008861b154c8a981e886170c341854ffb8d260bb47fd51c7931e138c56642b18762011402482b0a38b468c4e884d1139945568aa8b748907104c2d08482a3830bbc8e051c389be138c5c051c1826e047a7f5c5c71fd546fe03180651e7946f62e5862ea3770ecc0e38c3f9d7630fc1c951b98eca15da80dc56f203546c61dd91b0a36f16842cb86749e2f08041038f16a36b2a342688a8a9e2f16a42ce8f16a3671e740db51b1873a0f728d7ce93221d46b62a983bb0e3f15dc38f81eaa3572dc426e8b64a353443c52b51a7877e32528d2c55303cd45562688b708ccb154c1dd91548ba30c6c33285d098af04ec79d45d18ba2315a8d1c4d909be2e4225bc54f096d46863e18e8f18eb0a1c1e68c74a33f15245e4519d802e00340ad519b812a04228cbc3cf10f92a4e1de83bb1525464e07887969d4f2d7c75383cb1db23a9c76d895d10ce3c448468a9123260efc5a15193946e465c4ea4ea7a3263a9a8ccc2af008e437a8c9c3af22993a9e5af8ea7211b0d7c0524ea7a11a45341d68a3702ba3a9a8a6c3c507cd3a9e75382e5162d3a9e1d08aa3131a049c8c98ea698cb0ea438b8e930bae319405a914ca32f150c5f087151d1e248c5cc51958b7a3b045fd48678ad60f2443351939d863ab28c8c235220d463e760869ea097150c8258eaca31b050c0f1511d879644725f2c54917c9462e2a481e0a313033409f81daa30f081c00f801903120d128c2c27d04f6026c300515786ce086c047827aa13305ac84c4ecb8ad63b2a88ec3632239312e2b38c4aa0eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2064411889490b3361c42c82e710f5361e16d82e110c1033e1e280ce984f1af42de40cf8ce6033c43a88cb0c4a309a6bdc5751da2482a067c875019e189446541238246227a3fdc7fb24d5345607782ca819f008c0678eba90f3376c1268dea90bb080c1008de28b5f1ee442b40cf819e168c11f859d0402080c3018f1a824719b446940cf8246215c1d783ab019e3ce441440cf8b4e080c00982050b52080400e90d710ba413c2d780cf01fe364c6bd8d871b9a0b2c68a8301057a21e279cc3af0756004c00f83df04f20da479c889f0b3a16a433b82011ebe202c09386591a5d048e1d783ab0406004c00f820110ae09ec0918f391052202c44f85a70b3a049c3148d308247080c100812290bb169c2d785a90402340c6c98d7b2466413c42e83011b993ee61028207075a47c48f783928ff7095c1208ccc8fd71fec09887ea9047049c4114d858406006400f82071f720622069c3b501a535e69148fdb1b0a09146bc52399b02365c17f9238a577169c2ce928f876a4a0631391f09efb080c1038f7ca48302548e7484987760ef44244ea5979e3a9495452398602317240cc1290256206291bc3a121b548d62d182030b52081c19d834107a21a42919c299052a35ea317c62f1b9908b61e6828705a2071c1da839305e60bd411680c5019a0082918c08f042e09ea8dec2351ded46be30f861d12653cbe1688f2f059503461768c610d2a3d84940840b0631005600a800d01a11f663ec81e8a2e70bb41ad831aa24f14ec371510d82c21364186476981e21da2848c3d301de07b276bc5c31dad418e321858aa01b13642ba4bc3875e151c8488bc31d0115ae2b590099d2e3cac5d4468b8a9e30d2343c68b0d0e16aa7f5c4d9134d2f0e9118c7d178508b6143822c9deb0a1c76f822d85963ae411682a89d83157c36883cb0d69304e3218c129d6b0e6c75a92509d5f03cc8cd4c879d1e39f2358c5650d61303e1de83970a861b0486d46df9ec24a0460786df2481266638b8e931eb23abc34e47a78a8e449a31dc63f0c7616aa293c41b0a4d08ce014824500a62664119429f853e0a8c1c94091a0aa198439387a70d09021e0488087004132161258f78990300ac20d805322e531f60558c8698f3107c8314c639d2e313e1bb81e08e17015c7bc43f98b7e12241fc42eb8c1e48ca012c04f004a01ca088c11105d61c2c0b34c358a6215d206ccf5901b2175a615c4770a9e12e25e9c41b17a5308e13a8fea983b011c8124a9f953e3bd2373c5350aa21b9a60ac477175f14ec886492b807e10023ccd00d067d194632892368eab3b045cf46518ca2305237bc61f0c3a2bca118cc35046248c236fc6970b82189a328c301185516be2e086288a4f2f643aa92348a43014c4954391a35e1d32118c6df072208c21fdd28f18f90e461c883fb18f2195c64843fb8722196c91c439187221a5c8de43919ec20e441bf82a91f2e4a02118c6df184619447b0865b1aea09646408c630a422ebc11882910c5908c62108f611aea00dc34b869307f61c9c77690d50c4e1cc43cc82b50b9208c464285af189d148629386970a42167431345279ec20e441bf86f68a4301841c88521070e0e342938039183a4024165878d04da0cb41958f6d0999402601c838d0a4e03fc0559009013948de7b08c0e990f010474c4c1d8d264352328c6df0ca23072627cc87065a313a36fc6df04de182236fcc350dbe148428c869325751b7e91b838d070e1b7a95dc5830da54ae62cb8690a37f0d2c74844a788f213942535083825207427cac2870ef20f341c98a970046018c30d8005055531861e6828705da3aac63081cd06fa3e5401091bf2105409e1e59026a56f0e241bd8316a56b1a4c36a4eff818e3bfa081c103004203040a94ab5931e2aec1a58ac693f327e455a422d8b9a3cba002c22d00091c36008870ca5674acc659824b1b094ace132824d19514ac61758742a55f03bc8af52ad8ed61d82955c74b22f93fe67fc8788a5530e5c1a583dca54f1994952c2c11e11496e2b3925aa547157c358525187364942950c5190a42161a1e0c6c307814a661e29298a53f0d5c77b52278aa216f21e0c3c1244d4a7606582a8a5371afc887529986ae414a66accd51bce09846604cd584aa095c66a4e018786248a6c6cd8d1b011ee63dc825504b20904700514786ca451a94bc0f3059d4a561e2909d20291b9e373869ea5270ebc80a5291812e042a947cf61052e35d2940c391250147d68fa8d74a51b14ec23b812b22194a2e1e290c6a5133d84154444b88ee04a42258744a3b30d7c7e650138d8e47626fbc3ab2025378e6fb824d1bc549969328182a50f08a4155528581b6408292dc0ef24b5463e8c79128a50702d408250bf875a42fa940cf61055549fe04b8108a16b1b4c85a527d874a0a640ea527b9ec20e441bf82aaa4f318746d65277875e0f8293ac0ef0f2d15ce29b85729d23480c748917ca4df0ed493741a39f0a04a40d152738d9a37ca22dc45b07b947368e687888ae715cc7688182a4e30efc90e526f81963ae2809c3572025499e1d59266a4db0f5c8ad43eb97f618743de876307d549ae6f0824b198549a604b81c08bd717ac5ef4eb59d6a074a933c2ed06ae0c6a932ced10af1363665d82451b19498e3c48e93179d49860af8e7c9c2709641208e12a0ef0f2483b522f875a) (ReplayFast.packedGroup 6 0x21d655e8a0115c22b744c8818310a33b447f5484f877a154488846dfa4ea19461e69169050e0b2c11c82f503ea102c1be8393075a1de4563865122020f348b48287059608e40fa822d0ef227fc36583cd22d20a1c1658edf01a208e417a86330ef22b8c1dd8c7f225231ec3e48c010e2a1d2c391884f10a2175c7ac9251123202a4087802d031e0d4402a8fec8ca30a1c3bc8a4488170f348b48287059608e417a81f521ee072c1c983ad016a08b43bc840b0c3a2b52205cac70d9631cc4ff41f586fe1b7c1e6916906fe1a5477a80c301923b7c14382cb24f607d420580d10ef221d43288a3e83eb3fbc0fa487586fe0f3434a8ef5016a49ec76f82870596102c30d8f6111461a4c8b480d10ef221d43288abd13ea1b046394875850e3d8445186930ca22af44fa8ab10d7a41d217ac3cd06f20bcc17a90f71de903461d880d090ab0e6c3a5874d1d1e1c5c73e819103a503de1e680f6909b1344615429f9ec20a7a418c397237d1fe629e90828fdf3d8460e47db83923aa23eacf6120491f3e36192268e37014c6424667878a4a7a253c545094d09b613692488bb31b2492240f79fbe03da222c56308890ac65f382b08b5f080c8c344c787a244ea22dc6c1174900be0178bf084b7096c48e430b978e479215bc5c10bb109267b0830a840f0bd433341f788b615d20aac37710f9054e43a81f702a621d41028201040e47c4156871b072a0ed4458889f016a20a40aa888b077221540e180b5040608042eb87150e3a1f0474e82fb06021d0c15b8d6e840f054c43a88b10c36081c17087da840f34541d8889f05c2080410288a302aa20a444282e9120221343df86ed0ff20d84469415382a622c443a81f7875a34520a9c8750b5e081c0e781f700260814100801d02a60ddc7984153840e07dc10282010a86054c30d89010f7e1bb42eb80b505520ec444f8be10f9d054e1028203059a073c1ec81550026007c10082ad0e3602d40a9889f0bae1c743e08e9d0cd244fc7af42078b4e1674947882883ef081410088a3105208041cd81f705d230dc1e98831040a372a0fbc3d303ee215c124834f0fdd07de1a38201040a228c1e9859d0406004c00c801f040e435c8e7809904621f540a98f7d1ea607dc7aa8189098e0d4c25647d5868e081c1d88f948b5f21d43ea85af040208144518828918b0f541c948558026006400f801d1ee6314429b88c48b5f0e6c10082050faa228c174820318ca34542d787210e9a0ddc16580db07a6080c10388d924823d4c418885502be469246cc34722fa23623eac2e91bd60d843ea4deb8b4616741018201230a1f5261cc3671bd520b68e4874c8493080410288a322023a941008249105a30de8be8c650e99228e1da929c8493080c100824904aa0d2461c8c371d56228a752c3cd0406081416682cb0c664a126e5c3cd23212e865d089189b430f2c7a04d858d9622c268ac5a70b3a4a0205fc02f017e083a62ecdaf1b42113c6e54c518a823dca42ec20310ba2fde12082591c35234e2d1859d21ae473c04c86008fd73ee406747cd89d63c523bec1b31e7d19ce0aa88b08c1b18d463f41f783ee19cc41441f790060556009801f03ee16bc3e684e502aa18343f584e5024616742d486751a6518362ce81f70f9a16a427286750b5e007c00981550efa183244cc59d0026007c2d4820102aa31423e6c5af03ee20a42ce8013003e16a487f87cd03ee156c92185af0b3a004c00f85a9040e08040aa867511320c7a3e6c67702a63a543e647118d82238a2d7c82903ee16bc1ad87110ce61aec3608f1111c51c462768f648b5f168c2ce82030402461430185ae8ce7234c870889e8c1b19cc41441f783ee1834414467390ea004c00e88cb0ce6035c05d8bf68c1b183438848d98b461674101820105d220c4419c36123091c4636587110776432442247119d6e1874465460d8d960d1c46c82e710ea183444f83030e42432491a884502be4962306c3b10c1907de41481f70e220b8441987e691330ec41738874906742b444547f585b2222a388c6cb003e00640c487110fea0d1c91a47f58a860e6c422880b07763a4486d88988e231b2c10282010fea175c05a88331d621c42419c01f0032062410188328feb1b2c00f80190312080c3fa8833868e40ca3fac71d0f82240430d820504021c6c388c39b0e22236474882e710651f3609187eb18b91df610382011f4d1c4617387f48d070d648de460d840e080418cc319249a0c5a0fbc8290736168c0fb85a90d22238c1de86c10f9a23642aa8d851d4a202c3888c0f24a23adc68a874b0b6a1f0c35491090c1a1a0c340877c9d4b15542a187cd0d820ef41cd81f7219221148be87d91d6e345475a8f730e96057c0b285b51d1e1f0c75281eb173e44a444f80a90d061a04306923a9b0b080c103834706820cf40af8d8506ee0f3c6f58845113e45dc0f44deb840e08046f54ea58406081c100835b1e7a0ddc6f5c31702923c5a6f1c61b22f5376e27585888a3b490c2a2851c86133a941b883089b0f14d49394d159f260f7240cc1c910311c461cd87111f1d22560af84b8902b154c29b83dd1ee61d2c05a8e8f03d6036c08243d3840608141e98d148ff31fe40c1881490f7137c61a48238b46167410180130032080404e860104fd206634983d71d75200e36688de8fd720643f588029033)) (q (ReplayFast.packedGroup 6 0x33a03bc85700ee033c1488153019e0eb435d83e280ef20a403c867304021b7403b4079916219cc40140779b02054c14a829718e501d68a280751c2e091467a407584be091c665406d81e2318a032c4531b69016615981da809f004c00f867909ee0562026cbf71b01007638888b08033167400980190b52007433a8cc91131012e2a38013003a3a0406987c4806b13dc78a4031876630e2015c21f18ed00a602a80a90dc1009e1799130800f0bac0038d8b005200ac0139037197100ae0138cb9000e08246c54027804e369446980071b16092c01a8d95004e36940038d8b0056013469a804f1afe09d40188053153e16dc025404f80a616fc1228a9e809b00d46ca80071b16416c014404ba002373a018c0071b16092c6e9802b006a36540038d8b00a6012c6bf905b1a6a21447db402b800e362c014804d1aaa00d46ca80071b16014c0138da50056416c13a8d35031a092c03c86f30de23b543988bcd0e3637546e99049200234140188dce809b1e746de4035800e362c02980271b4a00ac1278035009a1cd437c8ad100f236f40c9879d1aa901360038d8b004e3694015804d1a2e013c2838d54809f001c6c58053049e009c6d2802b009a01dc37887011a2e012c6bf879d00d636f40278d35153e16343a9404f8402001c6c580470226008405382bd01c101360038d8b08d61c6c6e9404b800e012a01ac02711a63692003c0271b4a001c1388cb911a6009c6d2800704e232e4015826f1b2a09ac6bf823f006a1bcc76a8eed061e48f40269055090a373c1488f771ba900d601a8d35004e36940038271197200ac1378d9504d635fc11f820320d2488468b8d5518fa36cc0498d04806b009c6d2800704e232e41378d9504d635fc6d9841b04b5001e027802f1972009c6d280071a6a30b46d9841b006a365412d8d7f04c201d403291210faa01b4021810b00b101d66d9802f006a365465c8261000e009c6d2841b009e042448f805991d610d40e04035805e32e41958d5500a2009c6d2841b009e001c69a80350bd201d43798ed5179a37547b380591a0a41246bf83f9086a36f202cc0271b4a11445ec83f51afe12141888630809f00bc65c80071a6a06640c680be805f10e43044007800e12cc0178fe1197100be6d980271b4a00ac20d802f1aaa01440278d7f20b60c546ca8dd5032616ec03a86f31daa0fdc22784511b9e0164682404f84ae36cc0178d5500a2009c6d2841b005617a403b86f31daa2f4c7fe8dce805f36cc2f48203004e36946168113065601a462d8d950fde0ad41308d7f0f3a36f40cf802f1a2e31f42fa8d04805f009c6d2841b0056013c29380791a0a1bc402087011f560082003c7d7000e00bc65c843904d900be6d980271b4a001c82d8d7f0b7e0cac6aa8c2d185e014420d810d1a2e0b141938257005e24b46828291015601040ec80d6821b01bc06d810d0212095c2048924821b095c6d980db004e369420d806f02cd001e0138da51b2a069465c8007021a36cc20d826102cf042448f410d800e069465c8d95224209846d9806d804e369420d8baa800f069465c8d950406009c6d28c2d082a10d40368dbd1b661fbc130819f1afe04340498d0518f231f402086f11aaa06fc3848051000e059a086c0271b4a42146ea85bf1972067c6d98d17009e31e4496810d0de60a442428ed517a63ddc6e741a5841a10e40d2420d80be31541e6903d067e10e401d820300be0bcc010838918aa0f346168c2f1fca02847f08f7120fa43d2104c2770051009e01385b11b8e01247c840bf909e3652014c0291afd02f62238498809700a46c5402785d634d41048d17004e362c01482fe804f0d4c65c8027009e3e4402580451afe341412b8295015202f407082b50fae09bc6ca80bf17ba1ca484440bd8152009c38187050dfa3bb437a80bd041a049c012420980ce082417fcd7f0097012c7c842099b6600a46c585c50e561cb46de843b1f1a32e437f826f1b2a02fc104849d07fd082669a8d9505fe082418e91b311e11cb669a80291b161cac218872d197209c401f809e8e5b133c0378257084a066c48f88f504de0702395cf8d021601147c84521821e1cb205fc19f033236f47bf8d34805300a465c80bf1b4a0d4c175c5b11b8d02fe6d980bf1a2e193c2358dd2817f00a465c80bf1a0a00e402b82bd00c209046d9865b1b8e179c21c85210e560134393870101c2029c32b865d1b9e054c2e0905905d60e3c010472b805232e421c85e7052e1cac6e745219b66193c6e940bf8b7e090414a80a9017e11446d940298052369446985b11b8e00a46d285bf00a609046d98521190224b46e9844f05223e946e745b18cb636ca014c05304823e2c6e380291ef22f146e9846b1a2d00a601487330e623bb444285b10b7210546828f971b9d234e20d8db2910b00a437880768a431484428cf2d0e35213e1958d548dbf07bc0f68513189d0e2e188903e821b00ac7c4400780560434003838b0de601e2328c10f031e059a205c03d208d0c8e1958323023d0bd65e789e883eb072c87b837c81a30f348b48287059608e40fa822d1dbe034417a86330ef2102c1be8393075a194485681850dbe2b248af8875110a21444c48987109e2632442c9f713fa0ef429a89fb1e1121462a1885115622ae455b83bd09b23c22428c543181e2f8456288511585) (ReplayFast.packedGroup 6 0xfb41f883ef0a7212443b687630c3a117a1f5c8cd07d620aa293c53908b24ab424843eb8e56424c05a820d2232445435d83ea880b1cac88f840521fe233403684c707da168c2df86b70a4e1ca42c646b79b7e369c8548f030802372401f8429197516fe20290ff119a131c293881e880b43fc46684c7080a16247e786d108e2219c40f81c3116e22fc41d83a90ab216fa202c8cd098e1ada1f5c3ef07da14fc22c876307e20fac20285a98b52211a396c6d10b111cae03688b28e5301b439484c707da0fc41f7881f10421f4440e847110ce20442ac861d20b91ca60e181c50fa2207443388108ceb0fc433a47258f2e11ac6b8406d80da2332388c56b0e1312d45cf470591b61c0e26d880c8e030fb41f88bcf0cda3c9237fc4d311b51bf61ea90728deb10041ff800d23f51bce82084908de300fc370c061013901b603686768d4b0fb41f883ef0a72134c22b92ad091d19de1f683ef0ced01b603684c708e21adc87182e710c901b6263806d1056150430e86a48d6f11c43ef406d908e158435b84c707da0fbc30e86cb0a7e0e745fd87bd0ec6115c22f8471016a207c3ef854700d91ade26386b708e222f235bc6b70a4e1b1447246b78dc2149c42383d70abe1aec35b846b1d2d1b8626384711076464c3ef452787da0fbc29346a585ce071436583f107de43b42ac82e10d4a1b843f088cf1106440443446e187da0fbc23892568d4b21fc3ef88bf22022192343c6d50b11131e2638847232e1fa233bc39d0a7e1874365867689cf024c1fe84e68cef429c5fd467587aa1dcc25c4673a21e189431ec7bd0ec6117a31dc12924aa2aa2317c129101917d625184908b7b0834415444f8aae07141f883ef09aa449c227456b838a0fc41f785110e4a07a2263c4c70ad516be39087171f1d131e2de84c70b53156447244c78b5216f42d786bb098e07141f883ef0a860ea43a286e30e2a1d2c3da87211eb23e145f0869d024219a42fa862902c2063c8be88a91d2a22aa314d04303d20eec45a45f5824217d48219267114917d61f68191031a366c2198cb08b7b1aec2d481c507e20fbc2de8543075217d41dd86290e8a1b8c38a874b0e423d648be818f03d118a62ab88db05c2430c44645f58da222ca227c773089d16f62af84c7105616ae2a385828b5316ac2ae85a90c5218bc26381c507e20fbc2c186790a5e151c3a286e30bea1ed43e3863b17f60e8c1d4881b0fda20bc89185bd102d18ee2ce881c8c5f131c2c481c50d46157c36885830cf222a42a385bf07521632314c4c70b12155c31485570ab2102446e46298da2102445545f5918220841d485be8b57131c2d585888b7f0fc41f7853b0b6116de04b81b88b5716dc2d545bb816a4a422dbc4c71e2a14bc35d839d038a0fc41f785570b631d143da8bfb119916be2638f150a8e20aa2d5c40911b516a626390fe8b4f025c0de45a38a8614fc410459d8c3a24022c6c81d0da220ba2b5c4c70b11149e30e92568a4314fc46644c789ee131c406450b8aae141e22787770e4a3802263c4eb09e2131c46d855711aa07141f883ef224d131e27584c70aae236a263c773099e113c46d4499a16e1dea227c3f102c212e2222c3ab1e6510ee7eb86cd07ee3f5a20ace1310f1102e14e824887f330140a783b31f920a7418b43f78d7e2df217ac2f513c10fd674787c317410f561f783f10dc50f4e1e69138863b0ea4578431589be2f3c5d787bf0a161d9443d431180ce1e0a187c2051fee02ca17fc13504090bae8c08b5e858b090c7c042b3878a2a5c89e8235071219fc35282cc852b453c48c426d876a0782134c2690815004e009856a83eb004c0fa4261802631f2043c013010d096e009863a849f004c343422d802608b2113c013201108360098bc28413004c630420580263bfa081c0130205080e0098e988403004c6d141a58026312a0bec0131f59059e0098c4482a7004c629412380263fba086c01318d9038600984c681a7004c31e40cf8026111205fc0131805029e0098ba88127004c0be407980263b8a03bc0131dc9013e00990f68097004c2d540218026008200ec29f044d004e00e86bb0026169c2ce804b11624a04067404b86ee0dfc3f588b08067076c0ee83770063144c0f8401380260b8c0a9401d803a4a2c067401d9b0a004c11f85a30b3a180c42e401980661482009c077002600743f3856f00f2081410088a307a600643fa88b0803f1e4c27f401d91be215c03b80130ac2151c2d1859d0406080400e91850efa3a041bb8c891fa1007603b801300f215842a385870daa464c42b8077002601e42a385610b0e1b5440c83b310463f44027804a8033218443786cd02a5004e018885700ee0064009820504021f9c45180790b4e16743148d850039004e10282010fce228c03c85a30b3a080c2a3855f10b20f5416682cb002609fc30085870f9a024a009c55f0a8e004c00f80ff0f02161c7e780938d5a16ba00ec6dd003900c642b85a30b3a080c1008832803b08046e88d81052e054a00cc85700ee00740188bc706b2006200ec07700f200742d1859d0b5219dc04980a702462114458800710921a44255880b11c62e7c3e586ef2552227a053c07700f20074458884902a60e9c33f82d9014e0f741a38f7d1115029e3a68e93221e232a049c5a70b3a08046be8153052e0a443174079a576))) (q (q (ReplayFast.packedGroup 6 0x147e91580c70182211c018c10d006112de1c08557038a01b41f683f107de12dc7519125140e14bc05a87450b4619d43af867f02be4a64285844f10e2134c463450b87da0fbc43184d3114d12de2ab81c509324a4c25b449980da234424c889c8a0f457c263c0e901c6008225bc1c50a6a12dc227c6cd089d12de4548499111d127e29d870089330fb41f883ef0a7619b424c438187022032187c0e9079e15240f68e9702f6147c102830f07c903a60749158889f0fc41f781c520210e062278161070220441e78eca88570fc41f78575098e1e1c1b787448703113c0b083eb0a9e0e0425984b70a0e0fb41f883ef0a6a1b341ce9011098e10ac60b8c1f031e127c5f4450782be20e41e78fbe89f70e5c1a584c787e20fbc0fb8373202112de0b0884702be3f9c033820111a9113e1f584c7096e20ac22788470d76400a25bc4c707d6113c1f8854f09721ba43c584b70a9e0fb441c85350d7e19d445a8c17183e10bc39244d38c4a117a263c3eb07e2153c25c86e90f1637fa25bc5350d9a15d2227c54f038a14d433a442d868e49da1f2c0771f39089e1d783c9044d0e06036844f07ca10b44138843098e1f8c03688c70a76134c28985190702227444087010c4a1aec3608871219a22b21c0c48520de0fb41f883b323c2129425b87670922048418f81db07020e240608f2b237512de25984b689a714ec03683ed07e20fbc5e488710c4a220444e83b317ea078409080b509224ab422f44c7890a12cc03683ed09fa366a216c3e5085a14c42aa83f107de1afc80844bd80c247ec79044b78856141a216c485096610ae03683ed183e10ac60b4031879200c47f444058d8e0f721f2c44f00da0fc42028827105e20442a7842d0d760f92216c06d104e113c408862b0cfe10b403686c9104d10164728405108d10ae21784fa880b10ac20286c9080a01b4365900311591016315867f080a10b61f884b71da61a2a215c53b090a12cc03683f107de1aec27e8405183e153c808440580da464c3f143eb80da23821f2cc350f0e1dc425c815f1ef501b6395806d090a0fac2638405085610b446e882507ca14e2216c4d308561014317872b00da10b4417854721263fa405a8121119e0fb41f883ef0a4d10b6395806d090a0fac263850b085a0f961f284fe885b1cac31784d31d8219fc215806d098e0fb41f883ef103e14ec410861d08ae1a943af87610cda1dc43ae876b103612f42168491225e06343f6450b8a161622269c42b080a142c03684c7099e14e426988bf0f4e207a29cc42b080a142c1f588dd0f4e2092215c06d07d6131c29c88b90dfe14e420283eb11ba1634036853d07da0fc42fa842a8b1b1cac03683eb025204c4403912f113510ae29c83eb0e56101446e84c7117201b429e850b0c5e0fb41f883ef0eb610ac461861d0bf2115c4298761223a1dac44d8131092114e620285390aae16342d485bd0b62058440745b18e5614e42c685570b7a0f140af806d0a7a070c285835f211e0de42d8833e8b7b01b429e81c30ce916a62ab806d0a7a070c39585b11d81163603684c709a622f229cc8470a1601b424283eb098e432427f8588880b1cac03683ed07e216a429c81c30a7a141c3b3858d0b7a134c2028491091e057c09081310cd2488c93388368b7b1cac03684c71076488c0af840509aa43243ff458d8b52155403685390a7a070c1ea87210a0e1c54285872b098e0f0c491858d0ffe417c88b88908b1b14e41e185a90aaa01b429e81c307aa1c8449185070ece1d640e7862f0e560fb41f884d3085a10142d1849100de057c33f8121026216f40db8365114114e62d4850b0e5601b429c8821041a16fc41e844f100114e629c85a90aaa1cac03684c707da0fc42c681c50c761d7c3b087710ed61adc2a3820d1fd220ec09084d309211ade395806d098e0fc440f881109a62254911463b8a1618bc39583ed07de115c22c8625016a424c40990cd1021163629c85a90a1618bc39583ed07de141c3af845708b2186c31280b52126204c1d69023218d14e629d806c8a170fac46d858d105614e42aa872b0d7601b40e1853d0a0e0f543da87c70a16309c756888d23b221da29cc5390e55163639586d1039e151c1068fe9024223942d4872b0b1a01b429d84c707da0fc41f788bd108e134c0e286f28c5f131c45e8471119916fe39583af211d16f6395806d0fda04c494c87fc8b6319fc2d145a987d6236a283c3f107de15543a2406d80da22cc28388d511ca1b442a28fa88b470fc437e45398da22392283c3eb11b61cac2d485a30a72163446a84c7178222f438188470a0e20322d4c5391055168e29c85bd0e5516361f585550ab2209410688408a73163429c86a311aa16a42a284f30b02070c1f883ef0d76150c1d485b08b1b432429cc72b0a17070c1f584c7117a236c40687050aaa142c423922302be150c33a44058aaa19d21f5c72b07d6219c3f443eb87d6101427685390c5e14e439583eb080a13b42728805024e3a1444b453987d614e42a081c3080a13941f883ef0b1a20fc2d188d70ab21d1438a8f588b471cac3688f108b1b0fac29c8541080a13b426783ed07e212443b7871d101a2aa41f5453987d6101427288c10a7a0fb426783f109da18ec40043eb919a0fac395840509ca133c263882b0a8e424c7f480b5024214e423888b68a73) (ReplayFast.packedGroup 6 0x2e62290c52113a116f62858508819b033401043218642002a2d8c6db1b6916a60e48359042a0bb47fd92b71dc23bc462b45a7879a444a181c39d060645f22d1c3a103a916562cd8fd28b2713cc92145918d962dd2269c3bd09a5163e1da91888b1b2d6c3368b908ad7154c54645678a6a15dc29ccecf221d14c638b8e8a8a4f187430f8b0c8a430d2c5ad451f8d2a3be2288c11f004100a61de83bb151d000e001802881b3000c06c450b80061b92005c0030015002600180088a13000c2ca450782523ca2282d0711e1a1f1227dc54317c1139e1da801289a70ee45a044a58c6236ea24cc3a32459124616782351541123e1d790b488bf2c548f68b8a858f08d416380db189911661e2835d24ed0c661d8821505da0c6218ec31d089f1924809442b80aa0374206c7171d260fba1f8c6d11db50fbe00183a90a863d640ea8bfb021e00b437d43ed868e319a1f5c2ed06b2320a1eac5430e2a1ed493e890082ab47345d8400382aa124400143878e2a1e1c3da85d71d0615da1c0c3d10d1e024a001c003108d05ce04a81048007000c1d4800307d614dc2a983ef07e2070c0b9873b0f7e240400183eb0a6e154c1f783f10386144438e81d502e60f543c4857708a623321b9c095037905560aa88e486df13d42d341ef899e2fca0aac3eb0aa205cc001853707e20fbc8b387890aee070c39d87bf02aa1c741d485d71d0623320d2c67f229105ce36483ea82ab000c1f5853703860fc41f785510a2102c623c8bb280db0f4434486b8800701b400188e0812715a422f4033876a032c0f14031905a4aa2001c82b0006024c0198173034a20342a484e309b2239445e88b311b6055423c8565108e3dec3cb80310162139a0d2c1730a92071c7668fe9101a138c26c88e5117a236c34984790aca14b4057840d00ed05ce0d2880c82ab1b3429a83f107de07142a983bb0e8a15ac3a58197236100ce0aa88cd11aa3ba45e09141016a22cc29a86cd0066189443b41558006024c466848503de0dbc0aa817311ca228493683a3108e07c62a9922c82e712140a08d2920de451c4594155800612141b784dd119a14d426783ed07e20fbc31883b3224a05cc05a81f106e6305c0aa874486e7011425241f18a6a0fb41f7875f08e611620f7c381119905562a98846812714d400185510d7e024c46d84d103e207bc0aa853511b607c4351836f1dd22f048a080b50a6221da1b7c8db09a223520aac8c1107a1f840aa81de83e3136440641ef87e20fbc0e290b907861c42049c0930d7e154429a83f107de07bc5e081df1dd245042558377072a02d4334915b0d3a1ed43a281c50a4d07be049800311aa458c0f74173a2ba05cc0a0912505de06e40558087117907be2a88535099e07c40f7814106de0d940dd815f0fa60f0c2b5436f9d46144c28a88470d7e1544351853507e20fbc0e283c30dc61f1c39086a70cfe13340af862883e3133c18581ef83e21afc2a8853507e20fbc3a281ee861705041779125040a05dc03f81b883e3071442341ef8f6a2f3c4504093800620342718092834b137c46a4093881222f2018c56708f204f40a680310162103401040318ace11e42a481c703de3a5c6318093070e3eca001c031105612641f586bf0a6a236c00181a522c6113c3f841a58a6a1afc2a886a300da0fc41f781a5108e2edc0f841a58a6a1afc227400391b614d435f855107da0fc41f7844f000640442ba836f0f123a4c34e8c17183e10bc1858eef181641840d28be9060a20da001c4d3116614d41f883ed0aa21afc2ba87890946123c1f7901106e61dfc24280030b2210ac1a78091182e41bc60544d389f6134c45444fb8a6a1afc2a883f107de40441b786e709a6229c3128863233e1f72269c53507e20fbc35f855120220dbc2ba87891d261a741b9877f0b2616442c784fb0f4619ba25cc66924cd12de0e38f490822111c03b41f1a0221b5c61841a58ace0fb483b83c9245602ac0f881a5008a13146cd449f88c6379224cc8e507d612642a98535038a0fc41f786c9202112664238491a3261fa222fc6dd0d69113e1f883ef038a154c808438188e619da018c82b00621fa2019c3ed07de18f48bd4031870200c45e08ee903be45041bc8377018e03040198521016a01b41f683f107de113c463884310e207142ab86250e8a1d7c22f444f816a0fc41f7854f0a72071422787450ebe142a09fc16b02ea0812019cc69098e04340f64031870212dc018852f0a0a142429a8ea3093100c60188135027e04841f683f107de00cc24887670eda1dc43b1849f016a032c25c883d09a620d225cc0cb018202d4263810d1fce14e428f850a893f04d409f806d093e141c421449f826a04fc426815f108e131c36f40338a0e20fa018c06d07e2127c468883f1182153c018922b03b600cc45483b502be1b3443684b90eea443a018c0c7018200c429c449f80da127c46388430b1a031c060851f006222b22c6c06d07da0fc489281db113a0ed43368871091e3c8c5e5451f80da031c06080cb021a21c484882d9110d127e28f854f07e214e489281db076a16343b984b902be00cc41c88370d9a127a2c6c3ed07e2128c749848f0cda224c447885f0d9a443a29cc0b5018e03040658527021a1da2298c3ed07de189422f87630f7a443c94d86cd1169149e1f683ef107220d441e86cd0ce5)) (q (ReplayFast.packedGroup 6 0x152424f8f4885770024433863f0c1215e43c48e930a661d1c3eb824d1b06206415d82bd1929206e2f78c5a903316744ed48138fa61b4a407c3ad22651f661d189e08c7f00241ae856f0da600246d487d30c7e483435683cb213a0f823bfcfa10da51db610a804f19261dfc3b6475f8b3a25923a3c59d14251b964f8926514e517767a6902c8573383c15e8d1e816f470c2ee4009816e1b342049163016e002437282b913921ccc5c78a890a6a4a9c59b418f831e3fe2399c4e316fd1c1e35e91948b530ec42d44405877a101200ec5cd00391c1629b885486130d2c18443f58d960fd2378c6570ee91a2e268868a87f30e241fc4445878a1112373c4d525191afe3648fdc8d07151c01a44bd8c76256a219c4330979198e21986f08ca30a1c3bc45b5879a1a0a22dc277206d09267e68287078e0df41d6824887db0eec3ec43558d7e1b9a190c18b13f108261d8820884bb09741aa418588ea2dfa004c0b70d9a14cc004846f016e15bc1f6818508122a0c4a88b2f0b6a0b645848381170e044422d92a7249e37cc8bd84cf238628a4334861b064116d61dc83bb14cd061605b81850c76204c49f44b187720ef44a043ed801211bc20489c2864311e4065854921760ab217dc535073a07da15cc3b9077a2ce20f7c537073607da088c5530f8e1c843c48b9f2252410c48c85750cfe18cc0af80db03dd02de5b68009081211bc5b240098ebe1b9408882fb0966458c29a8009016e0ae41f683bb0aa615dc3c886ef25522cdc59085530642159c5754321877646b406d85530aee1e1c74781e902be15bc399867f202618cc38280cb180a0c821fac61d22f50fb61dd85350aa615dc3c886ef25521e247498b3916460bb42b38df323622bb43348347069e2f7c55742b98a6a297c53483bd0aa20e742bb85670f121e445248e930dde1c14065917b2552101430d8a5b069e324c51e4009935e25dc1de8551202646b42bb87870f123a3c74981e900aa002205bc535016e299c2a983bb057102de4d780b712ed0ae62bb87870f121e4474787170dde07a415c8a128643102440740b78776154c4d487f712ce14cc2bb91ad0f0e1e243c88e8f0e2e1bbc0f48e7f23e6494408780550ca200b405b832085f7044459642b9873639fc0c7917c822314d415c83b922c604442a885770f0e0b6416e83f50aa215dc52b83ed1489044615c83b902221b948b1856f0dae2a542a985770f0e1e4474786ef03d20b6416e82fb23620d1c0cb818f032616d458d8ae31cb6350c67582ed17be026425842fb8c7624da15cc5351032458c37291510aee1e1c1fa8b7c822314d48b189bf130212cc1dd85530aee1e1c74781e90f221bbc3c48e93235a037c0e2839d0d3a46c415c87470cc60bec0884675821e000a2eec5dd13850fb61ce87890f223a4c377917b0d3a19d41f683dc80171c1c0054819a2c629fa40bc9e317c229aa0c2c0f10309204e16c89348a630d1c2984811a32629fa0a5c3b30296076a407c50317e5202e13985d48c771c1431d880b21b11fa62b28de50d1e1fa2406c023129e0df2405c56f0c76430c369480786ae40c2298ce930a61201670a82411bdd18ee38283ad0c76423c852870507960eb41f0863b06be1c12401c49912851f461d4922c8dc3382c6ba463b8dc21f5c31d424d9b5609346c1463b8dc218ec20480a28c771b84493863b0fa114c686e85308eb714cc3ad480188ea0f023ffc051031a2a6a257c517095d1ff61d690f88467178411947f584ca092c70d47f18d7e27623f7cceb1aca06346a147ed8ca6399a2e4cb6324ca28e218fc5c9063d1fae1b48280845b3c9c11c822c8fd30b241a0424984920aa23f3c68f0ccd1f8e2e892988fc31a4c92e47df8326357a3eec5c120cd1f561c4811f1e751f4e2b28de48fa332bc1258d828f97405c8a947a38c9636ba370c705075a1e8c8ff44a988f21b8401f803b0951143e10a850e855f0abc3b38626804f05fc013472b85021cac13d47a7883e2f5a3d1c35d0e091dfe2e4876e8efb364464e8cab033a32c23bdc59720091dde3ba8e5d0c96398a3bac6490ca6397a3b9c1cb1dcd1dbe85182ac8edb08546238eb28ec31d845304767855e1734154476194b60c544bb47058e0a1d7e35d856f1e2210ea3aec429083a335a1fbc6cd07ed1d6e23983c08eb30b8449f47538812242a127c24f0d611d160358f6e8e7715bc4d847358d1e0d02399c55123711cae2e386008e5315dc3c487910dde0c0a392ca6b14f20c544bc47059e3e1c1238fc03f1f691c1620487048e23118c8324705a3b636d22e9c5d305591c0e1bb90228e031a4c14388c48dff255c4a1831511f51bf62a9871e8df73c3483881da85ef0bdc898449f8aca127a339c67315151ba60c3817f00411b962b783808dc72d5c4e4831517111b7e80b85fa8d8f2d343368b70895712ac5f246b78a2a40ea35ac943179e255a352c9570cda250a255cfc70955137e26f89568bf70bb41a244df89be23ea158c5fb05610c5609583148cdf05dc33740cd818a0332344c5750f221bbc2dac9d925522d8a004c7c3173e3a3c73e8d8722f619842da80088cef2d9c5e78b468ceb26049548a708ce719b453843e988de0fa2337c16d004118f635f895e8c7711cc4aa462f85520ab42e090a08c5727440c18b5a8c53005c00681588beb1b0c5cd45bfa38a) (ReplayFast.packedGroup 6 0x14cc5ae8a3517c21c743e090ea8ae714cc1dc85730a9e1364344457396ba48dc51a457180261544273c39d24590db63348d86820b152406583b502090af61e784e683db071c5e38eab09fa323a009c1ed129607b44af81ed00260af2034d2990cce1c340348f4f0e71004e004895b0a6615341e289151d0a0ebc00986fe857b07b41b682bd09b2154429985750f12493c486436d857a3a1426c8551121a15cc4a142bd8012256a0f6d197001207b42b882bd22c22ddc2998a81221a0db491642bd90ce00241d7856f216a0af22e4c4d921790af629982bc8ae315c400491970a66208a2b8c3c103d9077607781dc878315bc1e2863c83db465c2998009240a07b41e084d90aea15c43c4882d144d15c626c84731d0a17221e0d2050a662ddc51a8bb10f121c5c5f08e8516b907b600492050a6615c426c854d03da1fc42ba815508e60f043c48a4d0e9229720f6c47303d915c690285330ae21fc453d815508e62ec41e08b010f0e46845944571a40a15c43e889ea8ae314cc2b88c9708e62ec448487890e2e207440c45718a663a142398bb107821e24508916f163907b626c85330a9a14cc2b887891d263a1431f41dd879e3a5c0f6851301d20c3c0bd82050f02040401d81dc83c700ec0854105974e078c09e810500ee3cec87a410581da020c082483580ba0422411cb750a9a29fa2d8c0ed0b6120765d68b148fe3289c51089e30a9b0f0c88643f7942628cc11389ee85a3219c5ba42bd952a2d145cd8227877e4432004c2d11392089c16886cf0a9a0fdc15e82d100120b9c58840098012071c16888351ec23aac30786e287ef089c1688b6c857b0b4451682d1044e1b3c16882bd07ee00240c781f312250fde11382bd05a2251a0c7c39b0a6e154c1dd83f70aea07dc0c7830c8db72f845a342bd844e0b4415e86cf8d9e2db215ec2bd24b6002216ace930bb10af600482bd21861fc215ec2d115120f0c113856f0d461b6c2a8800905a214d415e87870f223a3c3e186ef03d607a45cf86a901b6057c33f863305aa208c81e834716da494451642bd8aa615d451683f716d9089e11382d11391089e00481f30a9a0b44004822701e62e3c54490630aa610240c292251621089e00483c70ade1a8c31e82d1057a0b4411342bd95120f0c51686c30a6e0af4783830d24ca19fc0af929916ad1fc61688b8e8fb328b45f08b5682230444504454d85a2255210dc21b05050b4600481f305a10ace1ae82b2880b026408542d185a210144c040d38a9a034a2d8c08302111016168840508e6154c31d92251341101616885b108091e964b282e712d516c600487a508e6154c2d89101001116c62b389a0880b101416887f0880b11cc202856f0b61101616889d908e61f643c380090f123a4c202475f93422eb44b74753992e258a3a2c12d024a000a202c3c7220a0a1c2a9856f080a18f63698ed8880b159c3af42d1880a1aec0048edb080a0b4431e4405880a430c004440585a21d4c20287891d260b4431d91a8880b1e4437787870f863a3c16880090e8a257c821891922522e7c0af80db0c6619fc16a856f0dae252c411839d207a0d1c2024785879a3cca3a2c74505a218ec3c287891d2620723c2c3af00120f1c3c38e8f0f8618ec2b79043173e44140af867f051a20dc3c286b7185120de1e39105051a0ebc31d854918511d4e48b85330ea615d23a2c2d10c761d1241ac287114505360a6813d0ecf039407580208c1f0ed414380cb174e228c75c876721be189c3078ec49067378c9374817879a071c1da8287019649bc28f87671e5d1c168878afa87ef0e6c1fb870522fa1c540cb8c868e931c5c4f18c71102d0fde73f839b0e0a06748be42d185a200243a486bb1db60fda417c2e714ad1d2600490c30e9120ae1738a048e9320ac168856f0db61d22416ce930b3920ae00482d10ade32641c086db18663aac4118829850e372a413c7890e2e481a399c1070212111c399482580720282411c36b1b2e2ad41a68f5a90433a1422c881f850e040a40ed10f1635092606582489033282c409c2e513fd1f662a98bb0870f0ea4299838685a31b2400487d9078e03cc782864305a60b441bd832d1e6d1f66004856f0da643643a4c62d18111d1e08381090e6700e406b454d809e1d9a22ec5330eca1d2422e44df87521c1a25cc15f1e5100263648008896f1aec78843ef811609fa081c3af0196228c8cc922a8013040c004895482232f84579400982062cdc29a800910ce040c54481031392040c08882bd88121cca088c5530aea1e248ee91a701be03740818111044f11d411341119d261c5c08885d9020615bc5c788c90d260fbc20482bd1459089e2048b7e8223002408189c910ce2a2408882271d0a1b8a113c4090a9208c425b8fe8822314d40888e930e2e28b40c18f591d3a2d5c09084b8820711cc00481030c761d1c88785670f7e15342a987650af2137c48a82270e891d1e31d89348e8b24d4372d1ed121918fe1268bfa8207102408142bb8dca260a12ed0eb14e509361d487d8820736d415d81030c12471c3eb824c82070aec2b786d30aca133c05b800910261ab43a2847908d613341e583d906ba05fc31f8e87020e04246c7810304d209c46958d751b56067412e463f86ba0f2c74442b985720b0415f8d18857715bc369823105760af60e38da90a06))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c1708183150a183c52f41ed81261e1c7478111002615bc4d881f083932e2c29a80930f123a4c3c38e8f0d262a241138be301b62cdc2ec822d162104ae0e48a17025628aa0e4c12702522d4a0d0c013145a14d4004801302222e2c04981c903421e240f687891d263ab458841ed85da09741d882ba839314d4004801303922e2c04987871d1e07b20f8d203044e2c920f6cb6d24062a220e4c535002600245c580930f1206845988a2c834314d4004801303e22e2a088c111061d060e4188912822314d40c18013001215bc192811103921b6400986c301261e1c3e184d90f123a4c3e780090ade17640d08afd164a07b400982bc83930f04088c0090026060c19286c301261e1c3e1878909b20444749871703921b0c3e785d9034228741698b2515fa0bb475583b11ec20aea088c0130012060c19286c301261e2474987170f0e1f0c2b786d3219a1f3c2ec8ae722360442192c95b10ce2da417081f31665060e29a86c3030506861de917b0c923c220c1c0130342060a18ac5510e2a1c5c38e87c30f121f0489486470aed0c3e0098b8e857b0af433b40ef81de1c52169c6db143907c604987890e2e1f620d0c54d1511060e00480131715048e0208cec820b114422686f281df1dc425d40a78e2a03bc38c40138d92004a03bc0e9061e038c05383e500ee0de406382050246439a077c76b0386112a049c54f2019004e07783d90026060c8c9856f01261b7476d8938812703bc00981830a660024049919312b613642a785750f221bbc620893f07720b749548104830703bc00981830a6613642a785750f0e3a3c90183d90ade1b7476d818f85c2299a0c1c0ef00122a341ce81f0820b249c2d489428127024c07785330012060c0c78a330a9e13642ba87891d2606840f9810483430b64505418f88be153c3e841838a66060c519854f09b215d43c387891d1e3a4c90181a08307063c0c188271fd5060e0c791ed14a504168878a02812703bc049854f09cd024e009800901de060c4ad80f10a560f5c880810507620f642b7809305d20b84555818102f60cbc3b6418392b6440417082d2820b0b840828b1d0f7e1bb40c18a1085a7298c0c78a10858f0f2c163904c81df03bc16841dd81e60772168c62d08e649e20eec23505a5068688789dc81df004c349856f01de06847558c33100e1b720d0c0ef0a6600240d081dd16ea153c26c85750f12252c29984b10196301416884d908ee153c004856f09fa1b746468d11224e113472d41dd834203bc0048b7503ba004a168ca79044e2c9a0eec53309b2153c2ba87891d260bb41d881dd04ba289415dce930e2e30f20eec5330b3a077212ec2150d260ec45ff828907a20bb40e48c6f0442087c05f81230ada1b7c29541dd941a089c4f141a19d0a03ba082c59d142103be0098533001204140d081dd04ba153c26c85750f0e3a3c4a588170c1e036c0778be30e490976004895b1692183c18a8b6e83bb1a4c410822d12b6036c2a784d90aea1e1c7478be3188224520d0c105002600240ee82bb034107760828013075a440440687011f9a0c9478241a1a202256a082c009034204140ee83f700260f4421641dd85a22dd2082c1a1020a0aec1a3880f00250416004825d0209068600481dd03422dd41fbc94b09b215bc8cf86c709fa12920d0c00900260b440d0854f10050c5e113893e834314cc26c854f0aea1e2c38980cb08b2462c91581210b9206840af8f7b0ec20b7c52242d18ade256c065918b0b7e13f4318858d1b75077600481dd04ba0b44299854f09b215d43c48e930e2e0c5c2ce8904862f060c48642d183ba219c15dc5330a9e13642ba87890e2e2d340c18a2484bb0b444ad41dd820a0774299854f09b215d43c4871713de2f8453841dd8a66153c26c85750f161c4c11385c91642049c1fb4105820a15ac5d841058f121c5c3158a3280530a343c240138012004c2b882bb005214cc5cd854f09b215d43c38e8f2406257c08281dd152904168cb8a5905b229a2014c533076a00a42a784d90aea1e1c3c48e8f09463a4c901810504ba2f1c4ac831705d224a218bc2ed06b2085418b849317bd097611b84b110660972258c0cb076a3c6413681db01d2146409d8f3b17fd097653482dd148d041601485330a9e13642ba87871d1e480c3c48e93020a0974875894484bb205c077825c820b00a4299854f09b215d43c38e8f24061e443778105128a12c49544105820a4aa41dc919f06122cf2082d19714e500a64ad84e3005204145ae823705d22b7211bc0cb06b2085475992b70512054c040823721e500a6269802901de205a271d19724090416954874f0eca0e5c1a5853303ee21ec2718b93020a2e0a15dc571147215c4009800905762e6c299854f09b215d43c487170ae22eb458d42bb85762e6c299854f09b215d43c38e8f240615cc3c48e9305da18f44f88a150fb60e7434f861b24f518f61cd85330a9e13642ba87890e2e075405a87871d1e480c2b982ed076218f431f83b1050e4a243ed463f8a66153c26c8573168918f63cf8a688ae70ee416e8a390aea1e2438b82ed07620e6c73f81f702420d1c18b821515c50aee299863d0a9e13642ba87890e2e199c23985730a66153c26c85750f121c5c31f87871d1e480c2b782bb01de194417488748ccf25140c1890e8c7f2c8c0c18a148c7b) (ReplayFast.packedGroup 6 0x7be2df906d0be6038c5338b2d0b7e07bc59d853114260e7444485530a6a062c1b78b2f166e0e1c2378e8f235a15dc3c8871d01b239f21b7c149127e0e741dd8553012e2cdc40a8387068e3a3c930836e83df07bc26884dd167e102459745318a6224c459d453183de133c2688b3f061624fa0f7c3bb0aa614d42ba82fb0f121c5c7498d87030619a42988a1303de49f45754531868e0ecc0a090f083df0ec41dd85530a6a15d40f785310f11036602a80d903a506760ce81971e5118ae32483548c330b9c50145f38d9a2cb22d0c5a120ad038e74d80e3012626d2071c0e31772038c8c985c9812623ea10ec21d0ce105c623a922481c705c407185c88baf2dd426b8b648b9305c42eb8f7512950f3e03b89be82e305c42eb811110ce26fa0b8c11111f503a638b8e930b91038e1e782ed22be0d6c0b885f301d2038a307c6330e6611b22ebd1970eb1172693e81828b7f024c4d645718e0a2d5a288cb1309ba2c2217ec0391ead0a6e2a1839f01760a6c88787b50f7e1d0c37682fc82df45040a1816e8537189405d829b221d0dc6274884a860f02240d7851084bf1b4c753425386e20c1a122c245198637d41298de0848f16a42b84245848a091c12f8ccc848b38641228cf68b5316a43ae81ec8b53105c211842519b515ee6dc8cb5033634c22b9cd2d1a46065464e457199b2338a257d00b095d020e0468083004115b63cc833a8ad7062c2b543e587ca2cac16f8ac48ad731642df44f9837606dc04b84f88a5705d40b5804e8a4306dc04a903889cf1f1c3908ba089c703948b244d985e604e487344d38c824942263cf5d203e040225dc09709ea0702258c0951d3d04be087812f000511362268b5e89273e6c1a2410d821a022424940e381c6025409b81b6894704040ff80ed004105be09f81b682d303cc93f410d90fa1da41c1816902de043402790f489271da4078816902de013c080445f8516186222ac3670af5112e11a90990ca20d84225445180fe0082226d18315bd112e07580e524620082216c3d11dee414c40d86b8826f04dc0a2802087ef0d8484d43e585d20b8455641ff851243d20fec1fd03fe1d0a1ebc3a3075225a21e0c76901e201ac192cfd50a2d0c7e027902902150c3e31a918e85a703b48a542bd862211b215dceef08aa36620f0c3a9133104ee1d98bf5027608140f04295817e1ae212ec54123e508b60788106844f02647c341f18c9e370a0f6ce3d1ca6107c67240fb8bce110a05cc9d5139203ec0f8862d052a07c431680b9044e151c84983af041a30a4056822d03da23b2116c6bb0da227641e388ed221e1ed48828980844f187411341ed85b626b205cc6bb0da202e44ec820d0c3a268488787b50f862604894864f1b5902e615d80b912ca443c3da87c303da259c896825c83db42b44b082e50ea502e630e859d23da31cc05c87b50f7e3a3c3768f5903da08b4433897483db1fcc15a90ad03da25d215dc9a323da25c214acc090c3a0a52113c0d5044e340a14ac65d1b59089e47380bb11d907c647d90bf21c607c44e5896d0d7a089c4d4829510ce25ea14ac6bd225a1f1c3e487170e460a542eb4227a1c625b485f89cb215a41d44bd41f183e2089a12ec86712c1089e433898083e34a2c35d81f121c6089c4b7822d8ab218741d4859d18e61c1c3da87bf01721fdc74786ed2086246433a8f58844f4a2c35d81f10c3a438c85f8971135e167463983bf0f6a1efc05a8e8f0dda3d6408380db03d6155c4e98fcf139e04c474289b683e3438c85f90ad1302276483a896e83cb193c6da40fb81f61b2c4df41c98ede0e2418f40fb81f626fc0e482e1136226aa0e4c1c91391036608780d883bb0d1c8d841c981f626fc47d81c903ba0794856898083bb4404170919712ed072647d81c903ba079617382e11325077617382e903ba26120e4c1c905c226b20e4c3bb073a1a4c30e8bfb00461ed43e082e91d563a3c37783dd068e034406d81e503d6057c2ab87e90a4103ee0e481f101f6275c4e082e711fa438c4d140fb937e089c0e480fa844f07240f88227137a26e4871861d0c5a08b2113c1c903e2089c4e390e3133618b430f822d8daa3742113c39d077a2fec17387b50f820b8437783dd068e089c8cb907912fe438c4ba42279356438c4c941f183e227044e5897123da268c47e82e1135e0a1c1748dcb132107c60e481f111e603ee17388ed05c20ba447788eb1d1a194407d88e883e307c44de89b912d616748f687b5132e1f0c1138979215a458c4d28edd1375089e3e191a1225a26920f8c1f1138e0b9c4cd822712f642b417089a8844f0b844d48e8d05d2262a0f8c39d077a18745fd82e70f6a1efc3e082e105d21bb437783dd068e465c0f889610f4a259c746896283e314fc63981d301723a3c0f8907912ea20a44b941f192ee1fdc0f6d0430cea24620e4c6bd0d9627020d0c53f07e9052e03b80130d9d024e36480778342024c03b81110296004c4aa414b9ef603a43cb817b040a052c26341838a6a45ea03bc01312aa024c0d0807700261b8a049c1ed030606840e381110d26004c00481c9150e29dc29a80930f123a4c2ec82e1149e3aac52f41c983da004c0048b8b0a6a072488641ed822206840c183d106ae49da0e4c3bb16d9060e29a8009002604440d08b8b0392024c3c48e930bb207b45368a77149e)) (q (ReplayFast.packedGroup 6 0x3640a4c1c70a6a05220e3c14b02c724c4034414985f200a40a481ef02c60b6422a416385f200a4009814903de0efc034814b090a153c0c58a0b160a0ea419d83f51621052617c802903de0efc034814b02920eac1b2853502c60fac04a82c682c7052c17c8069178200a40098535075607bc1df84850a9e062c8688669038e282c1d4833b1d39052e17c802901c6052c0b189ef00d2060c17c802901c624540b1c30b05f60be4014814b002601a40c581831462282c0b18a2486170be401481ef125e0bee836806882970be401480e303de0bec52b82d914fe0be401480130966038c17d91b5134e1e2438b853714ae47e4090814b00d215bc1d5836506160bb41e2926721f217448db8c5b06790bee0a582f90052004c2a784b303de01a41df831507aa133c26b84d117020b648aa836505f50f5618a83a505f200a429b80130dfe269a18ac2f9005207bc00984b3091e21cc290430b86ca13e20a5c2f90052038c48a853705f200a400984b303de01a41df82ed06b624d480d89a7061a1e240af871723f20b64090894b07561f8a06cc02901c6295a014c02900d20c2c0f9893113de036401481f30ce1036618a802980d20c2c01489310ace03640a5809305c627fa0a5c069061624c450580d981b2159c1cd8537077600a417c806906160714242818b0c560f541fc81fd0296133c323462b873614dc1dd81c5090a0be4034818b07aa07f474786471cfa133c31f45f58e2e4a0c8f940d98ace01a4185802906b6024c06c43b39d1e0f5219dc7b50f7e3a3c37683b281b314d41ce83bb0aa60be40348149090a062c06c8575099e2efc334869d02960cec3da40d98a6a0e741dd85530f0e1e2474787171cfa07ac43980d88acf01a4185893122462c1422aca2523da2db21fcc5350776154c1ea833b8676321a0a5c06902921c5c38e874d0f8246c46c3834702950ece0f4833b9d1e07140f581fd01b1024e1b382ed046a42647c19157004203941468778805301a41858149012600a4049833b1d1e24d41ea890c867701a42a9836705da0f3411a90991f060cec8ab802102be0a3484581e680530ecc1b380291ec2403a185c0690ace060c0f9830b122900a61b383b305da42640148f83191600821f5c1c1036e133c8ef430b80d21b7c2b3806907f20c2c0c1c35b03050c2e18583eb01250c2e26780690ace050432091e30616115404943f987f2154c29a82d58aea0b543c443f987f22c1429a8b1b07763c241ce862a8acf07cc2fa8a570bea282c17c806903160ad429a85f50ace04bc2888409091d04be1dd83a90aa607142ba8665061a1e2438b8375025e03622fac06903e61bcc36191230ade1b7476d92110a6a17d42ba46c38de614d40348713224628942a985750f0e3a3c3328e7d05c6036c0af86c313fd1c4e3798535074a154c382c5750dff1e2438b8e9324fa1a7a379c3f90de60b9c8aa46f387f20b9c372c40923551b7e891873a8d9b27bc338d1ed1511199e82180031231123e2478b148b7f47b44aa456787f22c12247c4d11625024e049894b07f3448c034431583e6295a049c093124d0b4636b8e2c858f0bb481c41c78dca25520a5c669177d00a60e6802881270b8c49a406985f212e40348093029644ac0e3414b80d20be425c856f029632647558f1f1865052e17c88070971024e0a5809300ed071e36689be81271aec17c911b097101ae29a83a9062901a633880930d9214d42b3854f0cce1e24749806905a20b9c1fa899a80d31b7c17c84b90ade123c04986c90ce2159c33387891d261e1c74785bf06ae1b7c1d981c705da153c00482f909723fec163828d07f201a42e8815300d6442a36fc0930d9219c42b386670f123a4c38b875f0dbd16fe4bd910f12e9159e04980090b7e27144ce85530acd199e2a7866680d30bb41d580688dc71cf43c446df93363ab44b646db8842366a36cc7f5199d086e045821a85e30bc402546cf874a14dc0e946c386b2426a344c093245a2722338c2f903e612e674284b88ccf2ec44e445f58f123a4c2ec8a5689730d4404982e1137d0b464cb922508e626e2009c4b90ce215bc168921b0026199c35d91710be9004e00989d085a30b441a8867105b62c32338c4b900121eac2b78670862b0c540e9445181121142338c6d3222d19ae13081be8ccf01dc4e246478752154c64a830d0aea3b4406c4641972e13745c3463d815600822dfc07712f9159e2398566861f187c1d3830e89731b2425c4531a36e4162290c537077e154c1868c950aea015406e87891d2616fa25cc3510a62038c25c852105c218f231fc09502be45aa31ec553144a1f445b645bf9d5a1032298c0e30a620d42290c5bf0a42281c2f9c07713a116fe298856f0b7e1b7431685271ba116fe2a985bf00120bbc0a09125061614d406380c1040a133c337807f0aea06dc3c883470dde46c22dfc56f0dba00241778141224a0c2c06380c1040a13bc337807f036e32ec1b38ac70c1209946e4453185c229fa290ca07001112e64ad863b12710d460f78b2085f749a404b8121097206fa149c64f0cae463a0c1c2ed07660504892813f0a41058e1dd839d0aa6071429a84d10d160bec18687870f120b8c0b18e9306a2361c0c1873f0cd60a4c958412f8a6e0eec2a987870f123a3c38b8e7d03d639fc09791f286df14d42ec84752195) (ReplayFast.packedGroup 6 0xb6c37581c11466284c32f81470272036431985da82e300a400181c70aa60f2c1b483e106f22eec0b8836f03bf133c2d441718796171c780860b067904b609682e5159904b60b881c680d7000c2b7812d038e00a40ef8537074a07dc0b88ab300d62b3a0b8c55302e107de0e381df001612140c580290ade07dc142820b0da63604112861f1ba10a161d285370aa62d442ec83c3067507de2b786090da617e46e441df8006002c5e0881283ab0d7c1b841c78006002c5e08e9b0d9905ce2a78284825b1b4c855400b80162c4c005812d0aa605cc5e787bf02c61d9458a8c350812144207cc0f91e6d04b674d8a570017002c4ab8003252600a4005894321c22432074c0e90532341a074cd0f1bd9002e00192930006002c26781250006002c07484cf005204b41b480952286466c0b7c66b038104b65c08b59099e05bc56c820b1aea105c2128d771ae60d4c65340e98006002c267802909ba03a4092c09724fe042c1af80970cd649a2074c0e9169d01ae30f85d900d60c3c0928c7281f30dec07c40e9a1c228a2005c003025a002c074836907960f841bc8bec81d33a6c29a80e905ca2912096c003252604b2099c5530dc615d2096c5350006002c74d835f02f20f1480a8379072a0cfc33f8133025a154c0e3857521c21e1c63d8b96838f19f451c87550d3904b674d812d026700a453889ef151642bc544412d8052286c05d8b56821f1bdc6e840f981e642ca005c10f0a6603e40018e9b00524a4c00540bb8aa614cc05d8d7a821f000c9498e9b005214d40058553021e0e7c3828a2c821f00a45ab40e98aa60b52005ca7115162a344f781310295000e0058b050016252c005800301d2043c0a18f9d018e04b40ea85d6821f03a400586e522a903a6001810f02863e7406380e9025b04cc255410f8006002c74d80290a6a071c31886c71b7603a427780f9025a29d2074c00b038e14d474d810f01d104b688787bd0ec61efc3b28625025a11bc230845d0aa602d48a08a7883ab025c0a18f9d09ea04fc0dc41c780162db20b7cbbb203e42542d4410f8a9e154c53d400b801602a61738934801702a41738003162205cc005810f005215bc3188b130cda375c0aac3810dad002e299839d0aa605543a787650aee15d423784cf091e002c584415582e60e748be8b15068e0d240b18aa5162602540b7400b812e050c25d81b9068e002a099c14317ca04cc7ce83fd018219ba0a4c1791d3d04ce0a184e908f2077c7ce81bb03720de4060807f060d04b6237853307e60fa42868456821f050c2748be51f3a011406084ab0cde16da07cc55301d314e42ba40558a6a0a4a001c0551296015400180db01e603a42a9845523a22b9439080f881d30b7402ac0e900aa24d2074c0e9025a154c00180db07760ecc0f540e99d3601544888e9b025a01548f6891280ab04b400180550aa6036c1dd81eb0e423a3c3a580e9060605ca02ac10f1d36000c0798054825f05ac26c40e98a6e03a2096c90d000603cc0a440038006252c0998553025e000c1738933025a2ec2099ce9b00062452097c003121904b629b87890e2e1e548f940b1a35a0b04809400b82be0fb2001c00b0aa6000c096812f01622bf2097c55302aa2db2092c02d024a1ed474781c5078607f4333412d80062892058d1d31761002e74d8a7f0007002c0548003025e075417381330162430c58a40b182660b9c0588097081204b458640b1899e2c6c058847508e62c1a058c5370776154c2bb870f05d21e1c31980b1092104ce17384d71612025c588812d8a6e154c5d885f50f11043e74d8a568007000c005c2e705c22baa001c12f0a6a02a42a985750f121c5c1dd830d0cca0ad4242818b05ce002c17d8e7f23e604b40928873000502a674d882e80ab0b64533400b80aa00a4415885b1cfe47cc016810f026602a4005412f825e071c50f8aff23da2d9a0e3c12f00520b1c0fb871d0f8243840e342dd9d3629fa0fbc1f705b90c2e38a82f59d1e1f0c3849042858f04bc51241d3a1c22c4a0b9c02915f504be0b9812f0a6a075416382e70736154c17a8b0b10d62ec423987870f1246b41708e8f0e2e074c73e42f58aa6417c38a87171d1e1e2417082e91cfa2ec45738a9d02be0fda163c39b0aa600a41738af305ea2ec20eac55305ce28245d887871d1e0ba41638e7c83a7074c3a281d485eb1e1c3c487911d1e1c5c3778e7d03a645f40af8121068e0dcc17382e915310b1e0af82c682e73a6c185831507a904be74d8029099e14d4097817314fe154c2ba87890e2e07dc57f82dda0be2bba0fbcbad0d9e2d9c0988b4682e72894097c535099e0bd42a983bb0aea0c343c4879102be1bbc097839703ee0d2418182c6825f133c29a85530aea1e247498717031600a41f5839b03aa02d41fa812f06a20b740b98a98825f0ad409743f587361c121f5c029142e443c50242f59d360f5417a8315a1c229448f68a8485eb3a6c267802913d2279c17a85790d1611bc18a42f58f123a4c17a43d58052292c53691ed13c10d961e88344862b27ac27789e486173a6c4f742fb8776154c1cb830d03ee057c1a482c782920fdc17389f2853707cc49f428589ae0dba0f7c28503860a6a0e3c677221e2bba0b1d2630d15052e2688c1482930b8430c40d9837e0404072866e8053052c0b1814905f200a407186cd05f2))) (q (q (ReplayFast.packedGroup 6 0xc31882eb1bad07760bc8734831f000c6bc8aca82e7091c0ef86db03da106c7244165800618c41758e3882c7000c226415f80062e120a6c00304bd052e02a854701be434c4ad40df81be050e89a8054828304446e840df81be250a099c6d522290496875867681bf037c35d911500a9044636586bd16f9037e02a8547219e01544ab86b508ee19b429d87bb0ed625542a386831e2a25442679178815302a44a540dd80062b7a062c003162d02c60018a90810f000c5af40798c3e1874585407780062d0a034c00317290156001895c8053000c753400b80062e72004cb7900071b2403c802900d2000c891856f193204d2001c14b022200244d68e9b00050026004814b0d9201542e440098d92002c0c740038266245449f807700060024142814d0d9211ec242854d11ce021c47b4003927e01dc0048003040d021e1d483bf0aa60714364838703fa021a001c47b0d92000c25e818b090a24343f28955010f0ea41df8553038a1b241c38e8f0f860bd482189190d521a9c4d383550c8e059406e86390c6e1a043c486230412142203bc93f029a01dc3648003010d01de00480771782021e0b988fa80ef00242e483b501be03140a186c90a6a081c4a580b1025e04948ed80cd099e0bd404381750e9607740de400980121b2403b8351127a43844814077840e1b240a0800300ed050629a829309790026004895b02820ad403b9293053101de004895b0d9201dc0af88f902c623c215ac6c906a2058c49e4299801247ac364901b024a252a0a0c00912b6052c364828512b2000c0b1868b076a25143c481411d264a4c8b9836d12990a4e1df86c920324a9464a42858d9201dc0a588fc84131c5c1d0921506ea142a103c14b12bd063e0a5895f0eb6255203cc6c900f2063a0b4c6e909990536004895a829705340a5873a829b05341048168831f05344a14169829a052c36481690016057c5a641698296252a0acc11702b1002636480090c76000a0a6c6c900ee05a2019c033029a205a0b4c6c900f205a431d895b0a9e12644aa414b8d9201dc0a541738a6a1b2418b414b829605a40b983cb178214d4364800b0c76256c2a7901b0aea1e247498ebd0d921ad20b9c1730d92002c48641738d92002c0b4863b07521b24005895b0a9e48b44aa41698d92000c0a5c8fb02671b2403c40e18bd20d0206fc549231902ee02e818880f301dc00589c9001601a403b89b500f2154c24c4055801605a402a80df078e01e4005856f0da6491c03b8553017627244ec8287220a0e1c4b740df801601a403b89b501be01540058077135a11644c780e105ae268206fc079001601a403b81730aa626b44e489d9101225bc1eb83871d1e1f0c17a891922522e7c1aa813301be037431c86370d02188c2de40e18016057c03b8055233e032c9158121136a052c4e640bb80ee27244ec896f134202ec3af405580160f3c070873b00a905a600485f281c3082400580790aa60e5c344405581c2002c03b89bf00aa01e2070c0770016276205dc30b017501e6005919700ee2602035c1bb037e01fc03c4013840e0382005c01302d2063c14283bf0016004c04b927f01b601aa142c013031e154c005853706a22cdc5d887890e2e16ec2d1418f8006485c001810d050901ae2a981eb0e421c5c624810a802701ac00580130aa60ea49168b7e802701ac0099193150501ae00980032202000c90b818f0aa6002c29b806b05262cb445783bf08ea1bf42bb80df01ba1e1c3c48e8f081a07a2149c00b031e08242a9853708ea1ca2104c2e106a1063e00988110026464c0c74013800615bc104910300262e1c0098209255e2d9402a8a828413004c5c38013165e1d6c5bf40e38cb63722009c0030ade004c88180e30006004c5be818585d2112c57140e38006004c2b791030aa2000c009800b0a6e11d42bb87872342154400592af01c629fa009c003242e004c5be82e11689004e0058537232e004c4008b2c80270a14009820908de0612142c18f14fd08262a885370e51004e1a885370162049423784d700262d5a09ac35b0411002e00192170016000c068c0cb076a076c09a858f17de128a005ca2500160a4c29a855301a20b8424c8a0e81a30a1406882e100aa2852068c00301a211cc02a8a2e81a3154c1cb91ad0aee036c17487910dde45f41a380d08527002c1498003021a0b844ef429380064abc1cb8293255e154491689e68017002c516855317621e2474981a080ab0e7429a855300aa113c578400b801627ba149d10113e10a16880800284931af418741ff879a3f2a0aec6c902b907de8d1856a83cf092440f40b7816e3b1a0c1ca070305071e1d78f3682e714d405c417186a22c7a035c29100d5057e17c84b880270be400941118316044203bc18b00ed051e06181fe824b0ee495340e38a6e0c72005d2af01c5000e03580031d36002c5e08a570aa604940148bb10f123a4c2ce849914090496588806b80d616fc001800b028e01ae005806b09ea0494001406b82be01ac2df415f80d6000c005814797822432096cd0b1ae903668f68b7e80d7000c0e38553025a0da404a806b0a6e042c08480b501b6482c38a87171d1e1e240f3857502be317a035c00300162f045148003025a01ac1e5836907c20dec04a81c70aa6002c5e0847502e20a0c2fb861f0bb205cc1b787bd099e) (ReplayFast.packedGroup 6 0x187429f918f0c66138c079858b0e8d0dce12a835d248e436440c422384463d7401e810a867f1c3405042af855e491c10442af9e0a1b4a069c287062e07d4380851f064e0bcc06982cc847308e4075847484ab03e412a80a484b30b941f442559d0a0f3479b8379067a0b241d68235098e0e5435d86330c5a0cfc3688259055e33540178254855f3cdc1d6917484b30f3419e823504b2098e30f861d1539096685683cd067a08d493b825914162a9c1578a3a84b342b41e6833d046a49dc12c8a450212041c01c8f6d1e2a14bc8c74259940247b456b425584b209541318df0867f3c147a242599c5e09646f34317879a439217dc317067e0bec825831c86170dd418591ed06e511d61e6849288e718b41fb8e2484172c4c1058b588587177c161446f81aa1e5467f44618a8a3d221eecb650d822e1a000c5e100010e6609c843b206900c629f803087230e64360839107b905b621d816c85533c34200803f037907261d882ad03920aa21b8c35921f90d261b88349067d117619c90170d7100b635e83a907ae00b2215c635225a31fc810842b0f8d00b62ac802c81f7180c07d860888af35ac67c818d1a9111566ad8cd3032a3882227cd7523fa45fc663444d817e0cf2225c515205d0a561e8829484db055c136440d9aa6103465a444997a203d2206c18d1a610fd66a8818d1a5d0f5e2ac870687931b7435f8d96871b4194241431b87fa39ba0cdc573063606340cd8d4e863732c40c88ca2862b28942068b74855f150c8c74289821a1b1a061c6b721a502ce14480c30166112415742e38b5e480a14cc1211d8508361cb82e107ad081e2a1923681a3034417482e506a1080602787dc838b1b4c9294105a326057c43386d5038a04120fec6571cd507ae5f385d2838b07142c441c387e60a62016c1c30c3a00b20f4c3f71ba1079635e86e682df03fc0b741df8d7a2c6a0ccc0c50416021a0c0c5971fe105ee30e8a8882a72ac456090e113ed03d65f58ba3031a2ff2066d16307923efc433895b01be05ec0c0878f10ce256c06f817b030202e4106820101ea48ac0668f4702a5063e6c98cb5033234c20a9c4fd0efa0d5c0c740f583020804433895b01be02e410680f502a6063e27e81f705d612920bbc2e3018905b636b81de827304e41aa4167818a002416c8076827300241a5808703160fd41a380550d7e04e40b2c2e7018904e61768bdf0762085411b8669201e492c104412f867e058418a40d1861e0b9c18b40c987aa08248f680c480570ec41c98c3f00560324162402d875216747618c730f6a00b474781fd03d219d40f5406ba42e01ac06881e5025e04e40a38109021603b4027813702d606da0b1c6bf0dba0592097c14708a204bc04b809500fe051c90b8bef00d607940b383b10272022463b831b236e104a035c139028e01ac22882ef02c501ae09c816d028e01ac90b86bf0dba077c09c816d037e485c36e86bf036e051c09b850f031d05b60a381770cde05b41034139a42e034409c835b03c90c1e8db8f6685f31bc43bb864f0cb639d20f6c61d05f104e609c8177035205b40f6418f89de059630483fd1b9104e60b281470216042406480cb01da00840fa818f24f6009c23f81390a9611a20c7c36102ca0424079810b054a03240a380ed004210247cb847f03ea032c3eb8609031e05cc0d984e92262152c1c6846882cb051c04b807f012a1144785802682c7051c044866f00d6025490b81550d7e058c0b2406b89d201aa162c3790c0902460d4830680031984048868500021eb439b82c4881b155c0b085068007000c53243e580060f9205cc00301710bae00182ea87fb000c91f43f980062a4a1fbc003161d0fd60018ddc87d7000c4bf43e98006267a1ebc00313550f560018b8c879f000c5b943c180062e621dcc00313d90ece0018a6e874b000c53e4397800626f21c3c00316d50dd60018af886e7000c5aa4371800626ca1b7c00316950db60018b6086ab000c4ea4353800629521a8c00316050cfe001898c8677000c56d431d80062ae218bc00315450c560018a42861f000c562430d8006288a185c00314310bee00189fc85f3000c59a42f580062caa16ec00316f50b5e0018b1884db0dac55a83211a4d0166006801700b209b216ac6cb16990b1e3608a3885831b5485886d2856b19442358ec4838b13143b441058ac20f0408241698d1e05a2053c129014e34aa082c58723261b52053c1290a7a135423b8557038a029c08287f8853311c4310862d1c7d0a4e23386b880971a5434b804a850b156426f425f8b8e1e6a123c72b0c1108260018a3683ff119483241e5821a00220e9c5e303fd061607987b324fe042403f8fd4821b0b9c001810d030a2e7417089b11685061608681e5041206142af82470abe1b2c2c9910103a5091e2c986cb21c20b8459d418596360b840c28b448413282c51c82e12202284a103c08903d907960868b6315f60b848808b20821b1a8c36a8207021a28cc0018b990d8a43843d08b90821b081c104800303ca43240868b1683cb000c35186d50d8a07945488b1705c22d0c22591a102c61d2c78e41e585c2091c0f28a5705d2112c52241e58d8a0ef460081e52251091e36290e10f422cea104ca0b05d227fc1cb82090896284a104c5550e0e28b2103cafb05c22c8422582e9157507b6027810a83bf)) (q (ReplayFast.packedGroup 6 0x4145848225150603645c380c716ca2dfc1de82230721041606c8b87044a2a0c0638b6503fa0414597823909cd041606c8b87018e2d940fe8951044a2a0c0af90e3145208ec143879f06ee0ec4882810484771f1c3908c7484732dfc4a8815f21c628a42a180d9170e031c5b281fd0e2e3a4c9278c6504ba0aec8bd4225a32e2542082c74b06062d3a063c951018e013459740c782be089435d8951020a2a0c06c8b87117644b406387c714523a4c8718b09221e2dfa112c951009a2cbc4a88105150603645c388bb02be44540638a2881b308e406c8225161108e606c8b0902be1b441738b6481b308e406c8a288473057c871895081b3057c85f8b650d960362112c2db0449036611c80d9161108e60af90bf16ca2dfc8f68b0905d22b3417082b5165d089676d8b2e84471b041a3910f05b21ed483c8b2e8337066c05c420b84160d3c1a6836e84170c3c1a5831c83fb0f6435183dc83d71a3c2768179018507a632d8e7883cf100c2e78400838738ac32d8e30834301ac02a40c78a86092435e842a814f250c0d0820b0ce60bac053911921c62d8c1d38b5707ae031c59040a785d606841058673143607a44da815716ae0ea45ac8f850e3a1f040948d2b014e11c42ce858d169e1aec6ed41a196b20bac36382d503fa19cc1dd81e7136a1a945ab861d03421efc37681c3143604341738eb704ba3d642768afb068e02d4245848d1b3603e40f541c38a8e2f2457d854716ae2d6487784f7169e14140e141e78d8e0bac0c581e705ce2bec871894283cf26d40f38a1a8417219c4a141fda32e1a920f4c2eb03fa082c5b18b5703d219cc1758471169e1a9434180971f0e286c1428b2084171cb427b8b4f08e22d5a0fec943018e07a4339921716422bec1758b590a76092430f8b630e5a1b4427b90ab169e18b41ba86090bf239720f4d0c905d5079e5ac86c71f1e1c743e082d50b3a2d5a0ebc067026e4312015c1f5005507560c883ec839f0c341c391ed06a1015e02b8731058505be0b780b882f709e4304414d8c9e19246d6409180fe0242087c08b20fd038e6e7864903f901a614190fb04f501361e38069009a1aec05283e7065a0532026c04d07e201340ea80c703ae0e84856854301c605ec0e781270262260454584f3030903de2cd92b881c7075407183c700d203dc0f383e1065a441c0878287051a03cc3a341e781c601a41e3804d06f60eb418b910704761a442cd85950c060be4164855d1f0e041c33c8593104905361bd910681ef01a4063867f01ee3f340a6839481ef075c03483c7065a441c1bd80f707cd075e026810f018e01a433f90ad13de28e45cf87c71d260e8c5fd8a2c83ab043c063804d00d219fc0ea81d714722e7c3e38e93179e3f3c51841d783aa031c034867f03ae1f1c5cf81e70f7e1bb427d89d923b20d7c80a817906f22a5c23a41e78b3a2e3a0ebc04d1d263f3c1ca80c683ab043c063804d215a3a144f7824d0a8605ec0e78121024e04c44c081d5151505ee02690ad02f624020e7c7bf0dda075c05a8fc282df055c3be410f88b2079c02680c7215a01a433f83e908ea1d5423b40c7809a42b4034867f1d0a031c0878a1b14e211640f391190ae205363aa8474821f031c1e38e850d763b6450d40c7809a42b47428a7100d219fc0b78e85018e043c0a68b62821f05bc0638291009a3a14368862d021d05be063829100d205bc197835f065a0d741e3867f1d0a1aec1f3837b059a0b2c31980db03d2073c347862d0dee02e46a982e502c22ada0f4c5590786407435541cf9d0a2d8a063ce85018e0a1c57d40c780d205bc19680c682df013485680691d0a3f3405286bb0da229c457d8b630cfe05367508b9e81f313dc948809702de0422026c04d01d73a140a6404d81d60294075806921b20f1c76c908d0d1e1a340718e85009a0d541058208809b0cb4846820905f6088c80f804d0c12110412c8805044a07da075c0690d5a03ac196929681d701a435680f881c70d741e383e106f6372a063c3c7220d01a603480c681a7038c6da406980d23fd412a835f06ba03cc0838109104a03ac41a8238818f034c0ae8255018e034c742835f06ba1b4c88181cf03d20bea112c35d212e41ac21f8441095a0fdc14c42238db242546c641e983d206646c041e9844a07a2069c0c704aa0d7c74283cd0d26088c15783df01a6094a157c223018e09541af8e8521b2094e05c808720960312111c0c704aa0d7c35d90d906aa082e35d8f1124ea150c1ae83471d0a021c06e80b107820664129921c80d3031c12a8373041601a474282eb0c62073c1af8157025234ca105c3731d0a095431880c7039e0d7c0ab820b0446049c69942238c6234cc0948b5884170abc86c8373018e073c12a835f1d0a055c1d4835d068e0dd42c48223099e082c5ac81290346095c692420b8cda049c1058d2486eb2b643368aba86e709541af80b8855f095407b80c6805b0f0c01640f78d76073c1af8e8502ae0abc5ac89cd024e03da157c1cf02ae02e409480f79a56195c76140c7855e0dcc35d8ec1215a09541ae8e85079a0dd40f390930582031c1f48475223e3e1c07b863322521f1c749857108ef43ac56a82e5162103de1e680f7022a3db223acae305ca2c6a1f4ca4505ca295a1d3c3a3074e2bea1cad0eb179e2e221bad0ad1472286c4f783a3145a) (ReplayFast.packedGroup 6 0x13141fa41d59b3a0b540ea42458a8e04ea111c245158d07463df86ed03a228920a4c4ed0291079e16a82c91c95061e6ba9213006e335a0bfc42f20c2079c209412983aa32ba05bc1291415027672a920d1ac1024e73782af1cb501c6049813502fe01c42a280b70afe3c440c380a306b2130c26280611f460274829803d06ee403a0c3c223033a061a111c3d9044502de0498135017205fc2a280b717ce0ac4786892b235e15ea098c27d1b4d02de049854502fe01c41ec821d016e0d6430440b785da1a1c30485310d1e16d45ef893880e305fc04981350172151405b82ab1d0a0b1c2bf82d117ce3c34838892b23ce15ec1a38359026201c46d484531a010b466cd828d12910b1e7888e85055605fc04985450446061a155ce8516da024c2a2817f02be252213ecdbf018e32ea0cecdb505aa32ea0c3cda71b6a3c0c4958dc9055e32ea0bfc0930a8a03642bf8f111d0a04d405c80b705da130c262817f207a0d0482987d706ee0e0c0c3810b021202d405591d717be085433482ab0c3606746ab8d97032632ea0c3c26904e2061c8fb419d8d420b1c5124187842208e20bfc35901b2024c2a281530afe3c4474281110c1205166d38dc9059a36d206cc1350126151405b814502fe054c10e80d91b52366c16a8cb11f62116c20784cb02f640ac807860706ee09c477b40d9812615140a9813501720a3406c8b8882a741c4495810a81b3024c8b18545026a02e41468a8b028a05fc0c385890d763a1405b8513043a04c451883bb073647b40ce8b13172e036410083d11df905160498e850a261454266868f0d0d04d6049854509da0d6c0bc82a9026a06fc04a8609043904d6049854509da05e428a8513099a0d6c15482ef037e212c030814521d204d40a9821d85b20c320a9c35b1fca3b5c5de91f723d104d6176851b0a320ec410a8bdf1e760ccc76b827c8127024c02a40db81921b5a049c0db02a637dc7888399026a054c6fb809300d6059a0b1cdf7041203640b34153826a02dc06d851b0a321b7436983ab088a1f4c3f386150bde152c176821d02a504d628c81351d0a1b7209acdf701b600a430483fd1c6204e41f2813501a1036e1ab835902c502de2a3854902863a1406d8359016e140c1c086d70876182418d41f39c9a0c1c72440db8a8e3a141c085471d0a050c2a48139087602dc28182d080cb0b9c1048543063201941cd80db0f6a0fdc34f40db81920b5c1a9856300aa3a3c3e189192252036c30740658632082406483f90dae0f5402a806b027231440328eb6819307cc02a86bf00d603220f9c029060601541c09101017207cc10481cf02720ea40588e9107810c0e1aa831904120c0c18780030a86021c35f9236861f150c1d28381061d0c668cb8054861f0e5c17a836f24e20f3a181c2090052059c06c83e485e3032c317428580ce0a120f4c65703d101c65b38abf143a0ea403840df81be256a114c78d0fd507566d582fb1b3106be1b0823522da091c2f285e307a506a67e0878d0681068e26186b88333145c7b14071851a01c40d1417788fe05a20aac1391b2d054e05f82f082630a345b840c186be001a048c383210e1c0a003c007012205540d481b5035e1a1c7bd855f24860d6c31886731a6627bc545813114e1001e0bb800702aa15742c9892a800f001c0bb8608800f07540bb809102aa06a40da80610f1a104c7b48fd50aba165c187800701120304086859304520c0c0a940079ed2001c4ad82d903310c3e35d92a3022107560d7815502ee06d40ea8609061a06bc0aa8177036a075416cc30f059a0b646d4430f9b36090c6cc430d9b6e367414c8daa85fb0bf449341d5807e079a0cccdb7096a35420bbc097012205dc47f82e9120d05de4a5817705d224820bbc3bb068e18743658eb6818301fc04b8f150896470422880e7064902460aa814b035e151c74083790f8a06d4060844b0121055602a80dd06be05dc0aa835f1e2210ec8b181af004e01fc1ad81a9036a0d1c00480b1001607541048bef061a407c0cc863105d637f20eac43b09a63c740b6867f0e9a11e40ea430d840a3e720bbc35b06be00240868bef02ed0c0e20a86e104860a6470382411bd1075635b81d4818f107c06342fd8bf2031a17dc421018d0b6620e80c685ab106c06342cd8832031a164c425018d0b0e26d80c6857710a406342af884e031a121c423018d00061218000818713b4061418387a211320b4c56502d101661da8058802702fc00941438306050a086c3d9021900ce2a4803284bf03fc17e41e18bd2097a0eac54303c1012e0258c10833b15642a1819d03aa3ad214cc417018d081e1d983eb040e0ee20aec15d08a90a3627080c6829f250c0a78956837b06f405c42858bce07fe0ff841284ef252c1a5894284bb022c040802080bb017419f4259837e411212ac1c10efa02e200bc011002e028207dc0fb02e5067e32b864f1c6506560ca82570f4e35720aec15d033e1f7a0b9c1730886031a129c471018d093632c865d1c4507c60f8865b0f45092613b8608847308e411dcdad0cb6370211cc6530cae36aa0f8c1f11b55089603f8f3482bb338c0cb8ca480531afc35d80290d7605741e592528253049c0948af48447257c360894a80e301c406341fd84160d241cb415f87e6031a077c0ef1f09041632a86531b9103661ac8318818f)))) (q (q (q (ReplayFast.packedGroup 6 0x13b478a81350c6101c6032807300e2434a039c06509da01ac0bc8073037e212c0a5919c80e701942768179018206e4786806b018605cc1968c231dae1a94039808880d70194276856302f2164c86980c3096203640a9868f0c6201e43eb806b018205cc611808900e60dd48fa82c9053232f41208cc480e702b4039408982e617dc3188cbf06ea01cc0f982d519e101ae2b1806509da05e486980c30d1e01e406c84b1044a16ac2c981bf109602240ad811500d501e6026868680d715b41e2868680cb01940358055012a065a035c06502ba05e41e2807900a9019602a8065242e0d7c0d184e902f241b480a81b700fa042a032c05500d6068c1c084e902da0e0421d814300ca073a0d1c179037e0d7c1b08055032f01ac06841958c120d840bbc01501c101e603f8095009a01e480a40e1818e0384300415d86c20302063c609002a182a056c2c90532337a016c3a912aa150430e86bd17f61ed43e1802d231e031c35e895b1dba02b2016c02d0c6a02b2063d163122902b614d8914805b00b44aa40a9808a042a053c1791e950276495880a80f30de42b6405385e615b2028c4f70171009e08581090372019c17f402587560d8c743821523ee08448604019836a3c4a00ac0150032087c2e085c3004a38ac71286991c51009600a821f1b6a170c2e085c7043e006400a80a51aea0f6c0888edb0caa39941808b4d165a0adc16d8b04802b00642ff809d00a2009c2bf8015004a09c43ce873504bd009635d823100f2042200ac21f0032363c2e28051004e171c10f8d750afe02742ff86bb046200642e1823f1b3236c460d80370f3a0a1482a8d4d1a261cbc37c80150172064c657827100a500560c584ed02963f843c18caf002a009467f40798ad20a14188846b070a068a029c79d0e6a3f82013c09d00a21b442e185c10032087c2e385c50bfe08fc6ba802700a601e40c3807320aa1cbc37c80a7052e187458840a79c7e395463c8ce680a735d413880a9012a02e40298e65014e3892029cd75052e014c6d440a79caa38341618197000235842658dce804f170c10f8019013a014436880ad018e029c13882b7004e1a94714827703ba02e2013c019014e0adc06380ad043e027402886d1223e020404a8157004e363a053c0c7013a10440538147040200440bb40a78bfe170c2e2821f00e60a442e38d750b5a08fc0c3820f0e5e1be400c8079015a17046cc823f014e31e42438ce70c3a254a013c0b904ee009c10040c7815a17fc10f801900a2165c0638fe1240205740de40c7803217fc2cb8f150a8e3f843c1920104b102b62e185c50a3a0142053cd751c42396418085eb014d014604e86dd0796006410f85c70b82170c6ba8ebf08e60fdc732830100a2021a04ec5c1043e36b436a81df0b82170c10f85c700320ebc1d680ad018e1e5405685c10b8e00642ff821f0b86077c1d5809d1aea3f0c0ca40ad8b82171c00c85ff043e1b4c2e181df075602741d683af1aea03540568f87032b1774324819483bf17042e380190daa43048ba41959cd20c0471340c78daa35d46868d090602497c04ec6d5245e1bda03cce1f1c42031c66940738562390a029c28d058601e42538b1480a300642e385c324bd007e3658b708033065400f85c7043e35d413c85c50b861e7400c8cd71c8634ec3ff8d5c8033065400f84cf0b8e087c6ba85c10b8617fc2cb823f03be0144732809d003234f2028c21f04de06543ce81df00a2007c2e382790b8a061c6ba85c30bfe16b411f85b9052e1cbc37c875700e6062c155822f090a13fc2618053091a0b1a029cd3904663502028c05300a235620efc195003e171c10f82791aea17042e18ce719d2327c14b8305091a0aac10941958b8e087c13c85c5030e35d413785c10b8617fc2d6823f032a0ac40ef8ce719c616e4243872f0eae0aac11741df832a031c7048e550b721c9c398871b1cae11ac0fd8d1c832b38ec71f8cd71c0a16e414b87270e5e1cc437c871b1c8211ac68d8bd5211217841468e450996065200fc21f0b82170c2ff82cf0bfe06cc16985c1043e077c168801e85a7130428041df8d2608c493d83fb03bd0b4610f8c1a859f36c40d9849b0a0636b42bf86991b69007e0d9821f04de17fc142801f05720b3c13c8109055624ea00fc4630e22007a00cc48d031a0062165c75912950aae10f82aa858f06346b142b199d2031c72c42ab8b8249e214ac46b0c9236ba12fc2d30f05096e1b3810c84430b5465a421f8cae17fc12983d5043e19741108b1121c61f747dd8a2c8443094c11082db009a2cda110c25305ce2db210fc5ff017f094c4aa40ad8aba16642cb808b04f209c412f80d7014a02b405786d108da19146d082ca80b70bb488083b107a2157c1be810b020e3fec637805b0556088410f8215052a02fc79d842d04b60e2c2408c4285570ec4083862f08d607c2099c65d1a5500c60188b9b02660aac02688670a8e2f241588b0d15ee294c57483a307ad0aae88f9135178e0aac12242b18266013443382e508b229045698ab715560e7c1eb4133826600c616391930562151c5e485270d960b4405c82e714a62c341dd803085a3151c5e482e705c20ba45748eaf15410b1e88c8b7485632d6c5e38245226a157c2d582ab8b6213fa0f3c2af03ce3c0c73641d58252075465682cd1965075615781d484fb) (ReplayFast.packedGroup 6 0x8c406d81b7039e26543c68469099204741a241cf839e09d430441cf83320be20e2c0ff055a092411c41c380220c7a0dcc0ed03ea039c04486bb0462008408d8468835f094449341998ef6066431641a1817e11ba0ccc1b9035e02fc0cc80890d7608c436a8c1b034206f603381fe837306bc0cc80890c361aec11880230daa06e40848343097e127c3f041af818602c40d7804d21aa07c20ddc253025506e607681fe835f1ff40d7834300ca028a0d7c0bf018606640d780e517ce04a20d7c7fd017e02c4061819901d61e3420980671e4e435423686110c4e173422782b9123506660cc81a38bce030a0d0cc130595066610e8eef0b963e5c0cc81a107be1dbc31641a197ce066e064810e8333427c38f8254832f01ac0cd4193819212a20c2cfe106220422004c489001102b605682570482332a032c40900c9060e94880ab021101e678d826280ef032c03b400380f2000a0bfc17f0005016e02d8002806300c40014181848a000a028c051000505c60cc800282db118400140f981f2000a0b3c5ab00050596225800282c71a1c001415d8e5a000a0acc185000500d601a800282ab1a0c00141518b0a000a0a5c3f1000505263e6800282871e8400141399d82000a09ad0bf000504be9218002824f42c40014125a152000a08ac5810005043e8778002820b438c00141038f66000a080c679000503f62ad800281d715f400140e589ca000a070c4f300050376278800281b713b400140d189d6000a065c55d000503262a28002818b13dc00140b38abe000a058c6d1000502a62c48002814f161c001408f8b06000a044c57f0005021e2a3800280ef025c03b80651fc101de00180970b26054c10e406b837606e404a80c080b307a43f68e6080ab09340e14037859239b2019c52d0f260562017c00304621aec950402b9e2a000a014cf630005002e88f8002801300dc828400380b203ac02c802b000600a418c805500120e9416e836f005e002c8d080330f6a0492005c05900120b7418c83a500560dbc1d1855905ea1c1c1c3400980120b8403b400980b201ac01580030012062c014831900aa002c0478033040d002e02c839d0012002c015800300523a348d0820b2555016602c8009041200ac0438059005208240448ec280b30f4401580030012062c02a80cb0152013422c9277245601dc0818059233e0c4c1c480b10d1e1f4c3d8836503c6029a058c02b05d600240c583191e9e13f40fb8d6705be04bc19d40a9805600240c580290dba0e04054863105d613f40fb8e72815301548cf8002811318741ea402b80563a14004818b022900ae1ac8e8507ca000c1d8805500560394059402b8112000c02a828700520f3418b8c99005502260018055220202a2001c3f7000600a404486d30c5a39e432d8e6681530f1c0e2408981123b6c05486dc81130224062400986aa002490b80a980aa0314026808985b601da004c1a102ca0022017c2090a860ea4001802901b63724082864b231d000e0178e85005e034400182350052015436e8163046e059a017c0d1000608d4054816701a2000c13580dd01520344001823504d609c4137802f0052082406d80c901fa32ec106819324720222054c0d10ffa0344001823508b20c640588077077e082401480a90615034600185e901a20154026823d0b62030a068c02f01c203440fe83c881fb00a46cb40d181c2000c2f48603056e0342070c3e501c2000c2f481e11ffa2fe406840e186d600be0018055005e013411a81968187182400a8600805f00bc03b921701f900be0d081668007030c017800281bb01541da82f08187000c02a8099012a09e400a86010bc6030c36980dd00ee043c05281388187005402a8003013218042f1859f018e025413c83190202038406181828203093c81386dc81c3015400a82790132038206ec00300aa005413c80990c02031c0e940c385e602ea044c02906320ecc1b6860d02e1000e06180dd01120d7400140fd85b60312001c0fd02ce022407e83470202186c0938209001200a418c80031d6d049e2e08055076a032c09a905b03b5040636e81010052374417081ec820300a4604838681fb3e1c02a408980aa0224093827b1ec203f40a182a50546085c080876705e63e520a1cec91ffe184c2d340fd80aa049c13d808901fa0a94085410f805238dc15f8e0281fb059c02a812704f6022407e8181021e091c2918404824f022402a81270e82042a093c0890b82049c316861b0052015409a820918e602d40a883e4826b0154313828b1145049e07e8ff30113022413d80c301b9045636e802902a9043e3bf80a48113171c02a81150112029436983cb07c20eac84a810f0455022608a802900aa1b7404481670272034411381ae822b00a407e86dd18120f5207ed2191d7d03663bd8ffc818708fc0618ca90482329c2e387b7196e193c65740c3847e095c1258d6f0b8e1edc6c4864f1b05017e02f87b0811f0c6404740ad9982092c6ef40a987aa07bc0624087824e021a047c3b306122a2a044c62d07ee38d2039c783001a3f62038c03f015101ae18c83f8808f09ec1408047226d01960328fcf00e201940a4808f09da0d844258085015a01ac8b1814b1e2a01cc09a808902b6006c84c80fd0f661a942ee8dc4815b07ac032408980ca05e4276807106c20aa416c407380ca)) (q (ReplayFast.packedGroup 6 0x36d2003c007000301dc04b8001012a18246da800f8cb236aa003c00700b2012403280a901920314038800e800f045402480c50072001c03281a880b33dec01c80a9018a044405f8db48093019405480e1010a026c01c87831ed23f5402c86b3022100e61af80390149003e023800f068617b40b8403980ca00e402440bd98361aec11880891fc2015c3ba40478346075201cc35f008e031405e8065014a02c401c80950452177400240398182011c062860900723e640db80bd1dd64a52060c0a5008e03140d881a7021203047cc90170009030602381b1021203140328311045102f602380bd024e06cc0e340bd809a476402380c50341011e023807700ca030405280498162037c02e4047808e032c1af90151d0a4a4c0e081bf200e0dfc024811302ea008405e815a808f05cc03281a3086205540ae80e306be03dc0e081bf067203ec90b8e85008d038e1af80dd02720172060c369018100ae06480e10055037607c809c81ab24ac068c0e50325031e27f809c8187035c9048ef2814f131427f407b8a460114837817280830354020818301ad01a667082af1c9d01666da8dc9059a0abc6d384331975014602c865500a10176016895e807300e47de803720e2042a01cc039098a00dc03484ff000204a201cc06903563dac01c822d0356131402e40699e1e01a203ac03709fd01a601b84c5035a13143c681ae805b00b4486403781ba00dc05f860905fa36aa01bc0e101ba050c01b80638212041c0308824806f11ac00240018002031401b8609032a005404a817502d601a40858109008618f201bc0e1018a054c000803701b6031403181ab0351018e06d80c5021604243c6806719a20a0420985f1068214ac3bd82630019000607080db018a06d4084835b00ce104c3bd8000806f031406d8037030a08947ea82f8806f03140cc82cd05aa036c0318185006d018e06280db0ef60d0a01bc65d19f100ce04380a680030004019804503450006022803700c601d40bd80c70186182412482711c4a373c33d80951aea383473284ff0966000203acc2505f201440308fd500ea399a031c037184a011403182f900c23f5402c80758d760224118871080c700dc022817b018e01e40618609049209c46e7867b012a13fc259864f033e39ec6fc80011c39016632e805880a3196472e40378cae01143188051006d015e03087111fa901460bd80c700f21824124827101c6025432b84ff1aea12cc3248e271cd200047074045886e00c201bc6531b5500ce084846b05f100c608480310cae0a52018c0dd018a00cc0ab8087005200cc06280dd0c52055c21b810b040a045c0ec8109020a021c61280eb00621b54349852d07a21dcc30b80f3051d00ce0288437021600cc01b8437184a04240c7840d01560cbc03180210652046c02280890daa03ac95a82930a5901168a48140806f10dc0188127021202ac94580d6806710dc06880c5241e1c34206403181ba18c406280b901a232d44338dcd0ce600c40c783df086a370487c826506e900c6084810b184a0224075804102ae3d2c0188dad02c2301c019864f08ce35b2006c00d006e08846734037801a0b546d6400d80ae00346488c6b0b8a05f2006cd9f0196003402b8c25006e01140b68f0d1e06397416481e704fa0472022cc250dea01cc0648e5d0a5a0b2424a8e6c806f3bbc006805708ca118c01b878d0dea01cc72e8075059239b424e90611be2348473a8e171cee3514385875100f500de0068057081e00dc90680e520c204747818d45031a35a201bc045006e3972022c09d1dde3f6402282ad126a03a4164812c801b015c66e8cf50b8a0ffc20180c9001a1e0c072802a80af047c66e805719de090c673405780ae1314830840d0239015e2fb878d19962ed46128eef20c21bd466080751942032424e8495019611a467e852d193601ec231872700ae33ea08fc2af1b59047605c80e101b61bd2076c62d0172055c2068dad1a62354c0c881bb1b72110411d4071887a24aa01fc061007e01c2067c0eb028502be2fd836a813b032c04e812f02a502760d1821c80f3178c061406f8d9629fa01dc06f0fde0abc22b4005800a04240838061007201c40d1803a80e33f8c0bf403b800a042403080eb08da041c05780390042402c0cc807101ae00ec05c80db036202540d58413023e47043ea859706f24a1a01dc10900c203ac2368107015e00e40108fc10316028401d8079042a086404e84c505ee033a04ec41309fe1684257407981d601e201dc109020e00e4030818b014203ac23680af00423f04089803b00f3265435c87fd0da900ee0c58273007501c60cc800502120184075846d020e02bc01c80211f8206040dc84a103623ebc089813d071e13fc06785d5013a00ee1348340804701c47ec40058076047407380ed01d6022435d823108ca05dc23481cb03f2008c0028021037a036c3c682bd07de01e20dec449017106e6075808905824754740417781121aec1188529050a066411c403b81da022435d8231007614942948117092e0e3201dc0e701da02240cc86bb046206e401d8faf040608e40bd81768373039c076810b008200840e58468823b039c076808903321aec11881f5038600848e5819901da070c0dc80e7004207d404486bb046204740de840f08d211f427f411d833207140fa80890d76) (ReplayFast.packedGroup 6 0x8c3498001019604042d8919700120054007870d1e9e062408d80c307a2072c08c8371003e18c422f8012801f000400585fd002a001408581090032000c01180cb020200241e8800f011e065c28d8157024611ac176806d0095002e002810901ce042c00c800300461a4c00080cb0202002c00b801b0212039c0858023003a0d642d9821b01ad007600080cb0202008c085810901ce005c0798693001202e40ab802700f603d431682a705420c9c141401b821203cc0858001019604042d8919700121c347a781890236030c198833506e20c8c0e5801f008a05ba005c005021203cc08580190006008c3498009000216c48cb800b0e1a062406183d10396046400f8238801700640018005021203cc3e580b1004600241e8800b015e1ab40f8400b821203cc3e5800901720004065810104a240cc13640058032000c1e8800b0032000c0028001013203cc3e580e7010603fc00d80b1001200741b580af00b61ab431682f8803b00042d88052800b006c00080990032000c0588009000a190c35786ad00be02bc1a0401b8002026400c80030162008c34980090b62465c7a7818907a20bcc00d81cb003a041c00287470c861ab402f801f067a0dac2058fa71f3e08e200ec00101320064001919700120f44065845d01fe16c40c481cb05e63d3c04680b1004602e4080843908d60cdc19782390c5a00740e487b904d900662048000802f000413f8043003201ea007c4350001000e0008003000e02a408491970216003c088843501a5000e36a8009000216c48cb80031e9e062408c83c5009a072c010862d0ef63afc14f87fd047a3ff478d80010196040474286310046002405c83750642005c32d8d46804300040658101232e00240018e850c6216c40c481cb078a04643868023017201140478519004a042c0b780c306560f7c1ae8393053a008400840258472002e21c80008007008c004800101960404012809900523a140ab804502ca000c6ec8083028e03b4131901f0872002a014c001004a0264316877b0b4a013490f869121aa001407f8e85075a000404c809120f60b141a2402580460004065810100120424014862d08d607c421a80d9032e00940ab40299d0a009e00080cb020200240ab8045032d008e00085b10196021c0828167027618b4022401f85423f1200ccc2101ad005e1ab812706420dd43188d3e800b042400084370205000600080070d7608c400c801704ba072c04e808900ae001200bc001000e1aec118809d0112005c0e680e7088e015c2364001821211ac04e8001000a00a2000c10901e211ac085809d0012032404484ff014e003c00084c30d62044200cc609013a00640038089005e00ac0048063097e07e4234401983aa027400c803702a5006600c803f0139006604e815301ca3bbc011878d04fd005e04e800901fa033c063400b8fae3c6a003c007015200ec00b80190016001a00cc0810116002400f801900f219743268e26802f00ec0048007003e18240288055015200dc004803b002e00c407e80331f620844316803500c2009c02782c51f4d00ee21b80a8806b00241b583c507ce0eb43164007815210dc0008009098a00d2000c00103460512000c007000200ec092892a807700f404e4001800e00043318007808e010465d85f705f60abc7238007007501060248cf90082067467040499b6a012402082d51b4d012616a8047000e01a401dc0b920c200ea023c1310082011c0248e61059233e2024c2bb048633aa023c1310082024c67940419e060494039401f8d76050c1a3804101721aec0528111003e02cc01980470b22464c03782e302c2155c18a83a9076e069407740478d962892020c6bb096e0d1c0528110807b001c3d740358286031a018c02b013a028a013c061007a009a015c00700e9009e0508009013d00863fd86a50072099c11f815723ea4acc84b80d90062195c2bd401182ae0dd41908d32801f00a404380c9015200e4055914d07560eb403e920901ae00447a8800f026634da007c0290192021c01c80b9016e04ac31280ec801719740074009800e01dc084809d252200240b98c3b0056002c0c18165015200e436a906f080e009c01084b102d22f6c144810d044500860038077001202749488c3b03060424033816b0041009e003809d252201dc084800902e630ec015800b0306035c203906f181a075a004c0070072066c0038077013a060c084800900d6009c0338136804f001c04e9291001201ac023812100ee009c05486bb016a00e408680410c3600d4297828903a21a6a020c007001201ac03b809d004e4a440208047000e01dc0048027021a0374035905b0152042401c8995021e1b5431882890a2611ac35c84b1065a1fec5634047800e102404e400982f2002402385e71df5011e00380dd06b60024003807701ba0cac04e92910072420409f810d158e0a243fd4009800e0374195809d252201dc08482610072062c11f836704ea011c05981670c620a2412d8f8b08d6056459682db0012193c02440099a96394473880091bf501260c38e111cd21ea46744047800e00e40b14007818a03840248f03000e011a024c0c5000e038406d86f503a9001e0d580c5000e02fc00080c501b6066405e8dac800f000403b809700fe036c7ea80048003000400380a9018a02fc01c8edb0222))) (q (q (ReplayFast.packedGroup 3 0x44aa815f000600e405c828d001a03547254005800200144af400781960ebc0a883e3006d00160008003029624fc16d81351269000e000894b00020ba41708927127e0b9c15a89348003032c00c80030002001c084846b1831000600c800300460014005800f01b20004013810901e61f2c06583d10bf63bf435685c500122b540a68c5c8013002c06580190006003c1e88efd0b8e001408480f30f9603648fa86570159000600c8003000a0424079800f0f96002c08580b10046002405c8001019604042d891970e1a3d3c0c480c307a2046477e85c30b8e3e9c008836b04cd003e0058005021203cc08580190006) (ReplayFast.packedGroup 2 0x343e1893f01760acc018400f80020024005c95b0002000c01c80b9000a255c74281e5128500260008005000602fc35189550012039402e8957075e3a1437d815f0c621a94721400981960004002800902a200b2004c001000600e40cc80090016003406889568017000430e8954801300040cc89550c3a)) (q (ReplayFast.packedGroup 1 0x17404381490202002a001c001000600e400286a312aa1af4004895b0aaa003c242805d019a049c1d78f430c3a24540a7800721d60e8c0cc87b507ae) (ReplayFast.packedGroup 0 0x196000400286a30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26454 : (runProg 6 (evenMask 217) (s26454,get4 s26454 0) p26454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h80 h88 h91 h99 h102 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4087 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5087,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6254,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7582,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z173,(R Z4386 u102 102),Z173,Z173⟩,⟨(R Z1040 u88 88),Z5267,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6616 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3011⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4753 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨(R Z2293 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3382⟩,⟨⟨(R u91 Z555 91),(R (R Z4934 u60 60) u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1489 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),(R (R Z7410 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4155 u102 102),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z927,Z5142,Z927,Z927⟩,⟨Z1834,(R (R Z6326 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u56 Z2750 56),(R Z7705 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z191,(R (R Z4459 u60 60) u124 124),Z191,Z191⟩,⟨Z1131,Z5321,Z1131,Z1131⟩,⟨Z2178,Z6759,Z2178,Z2178⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z459,(R (R Z4790 u8 8) u102 102),Z459,Z459⟩,⟨Z1359,(R (R Z5518 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z7158,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3462⟩,⟨⟨(R Z588 u16 16),(R (R Z4963 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z5962,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z990 24),Z5202,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1864,Z6378,Z1864,Z1864⟩,⟨Z2831,(R Z7744 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z275,(R Z4595 u102 102),Z275,Z275⟩,⟨(R u24 Z1158 24),Z5366,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u99 Z2220 99),Z6801,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u62 Z3268 62)⟩,⟨⟨Z497,(R Z4825 u8 8),Z497,Z497⟩,⟨(R u91 Z1410 91),Z5576,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2338 45),(R Z7270 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3585⟩,⟨⟨(R Z617 u80 80),Z5011,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1568 29),Z6046,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4326,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1006 24),Z5228,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1950,(R Z6538 u104 104),Z1950,Z1950⟩,⟨(R u49 Z2895 49),(R Z7807 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4699 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5411,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2257,Z6847,Z2257,Z2257⟩,Z3321⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R u91 Z1447 91),Z5646,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2412 109),(R Z7372 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3674⟩,⟨⟨(R Z721 u80 80),Z5060,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6142,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z7498,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4015 u8 8) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4109 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z5093 u102 102),Z883,Z883⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6278,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7605 u104 104),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z178,(R (R Z4409 u60 60) u124 124),Z178,Z178⟩,⟨(R u93 Z1076 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,Z6630,Z2151,Z2151⟩,(R u91 Z3038 91)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4758 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1330,(R (R Z5470 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2301 45),(R Z6984 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3422⟩,⟨⟨Z560,Z4941,Z560,Z560⟩,⟨(R u93 Z1493 93),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7419 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4178 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,(R (R Z5154 u60 60) u124 124),Z933,Z933⟩,⟨Z1838,(R (R Z6334 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7709 u104 104),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4527,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5330,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2184,(R (R Z6780 u16 16) u80 80),Z2184,Z2184⟩,(R Z3235 u61 61)⟩,⟨⟨Z472,(R Z4798 u8 8),Z472,Z472⟩,⟨(R u91 Z1392 91),Z5536,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2324 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨Z599,(R Z4970 u102 102),Z599,Z599⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5986,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2519 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4250,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z994 24),Z5208,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1917 109),Z6406,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7748,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z285,(R (R (R Z4609 u60 60) u102 102) u124 124),Z285,Z285⟩,⟨Z1193,Z5372,Z1193,Z1193⟩,⟨(R u99 Z2229 99),Z6811,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨Z501,(R Z4852 u8 8),Z501,Z501⟩,⟨Z1424,Z5602,Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z7282,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6070 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4335 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6550,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2946,(R Z7812 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z331,(R Z4734 u8 8),Z331,Z331⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5425,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2272,(R Z6860 u104 104),Z2272,Z2272⟩,Z3333⟩,⟨⟨Z539,Z4908,Z539,Z539⟩,⟨Z1456,(R Z5719 u102 102),Z1456,Z1456⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7383,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3708⟩,⟨⟨(R Z747 u16 16),Z5066,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6173 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z7525,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R (R Z4039 u8 8) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z5109,Z907,Z907⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z6298 u16 16) u80 80),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2713 113),(R Z7609 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z182,Z4431,Z182,Z182⟩,⟨Z1095,(R (R Z5304 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2158,Z6656,Z2158,Z2158⟩,(R Z3046 u124 124)⟩,⟨⟨(R u1 Z420 1),(R Z4769 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1348,Z1348⟩,⟨(R (R u45 Z2312 45) u61 61),Z7021,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3433⟩,⟨⟨Z569,Z4951,Z569,Z569⟩,⟨(R u93 Z1497 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4190,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R (R Z5175 u60 60) u124 124),Z959,Z959⟩,⟨(R u99 Z1847 99),(R (R Z6345 u16 16) u80 80),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7722,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4542 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5341,Z1146,Z1146⟩,⟨Z2188,(R (R Z6786 u16 16) u80 80),Z2188,Z2188⟩,Z3258⟩,⟨⟨Z478,(R Z4803 u8 8),Z478,Z478⟩,⟨(R u91 Z1400 91),(R Z5552 u102 102),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2330 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨(R u93 Z1531 93),Z6002,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4263,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z998,Z5215,Z998,Z998⟩,⟨Z1937,Z6422,Z1937,Z1937⟩,⟨(R u56 Z2852 56),Z7763,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4655,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1198 u88 88),(R Z5383 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2243,Z6829,Z2243,Z2243⟩,Z3300⟩,⟨⟨Z505,(R (R (R Z4865 u8 8) u60 60) u124 124),Z505,Z505⟩,⟨(R (R Z1437 u27 27) u60 60),Z5616,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2385 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3619⟩,⟨⟨(R Z693 u16 16),(R (R Z5044 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6086,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2557 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨Z161,Z4351,Z161,Z161⟩,⟨Z1025,(R (R Z5244 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u56 Z2042 56),Z6562,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2982,Z7827,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z335 103),(R Z4738 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),Z5433,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2279,Z6866,Z2279,Z2279⟩,Z3351⟩,⟨⟨(R u91 Z544 91),Z4920,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1473 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2456,(R (R Z7400 u16 16) u80 80),Z2456,Z2456⟩,Z3716⟩,⟨⟨(R Z773 u80 80),Z5072,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7552,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z5122,Z922,Z922⟩,⟨Z1830,(R (R Z6310 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2731,Z7620,Z2731,Z2731⟩⟩,⟨⟨Z186,Z4446,Z186,Z186⟩,⟨(R u24 Z1111 24),Z5314,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2171,Z6694,Z2171,Z2171⟩,(R u62 Z3169 62)⟩,⟨⟨(R u65 Z446 65),(R Z4784 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5502,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R Z7099 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨Z579,Z4956,Z579,Z579⟩,⟨(R u29 Z1502 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),(R (R Z5191 u60 60) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u99 Z1854 99),Z6352,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2805,Z7731,Z2805,Z2805⟩⟩,⟨⟨Z265,Z4567,Z265,Z265⟩,⟨(R u24 Z1151 24),Z5347,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2211 u35 35),(R (R Z6791 u16 16) u80 80),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3263⟩,⟨⟨Z489,(R Z4815 u8 8),Z489,Z489⟩,⟨(R u91 Z1406 91),(R Z5558 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2334 45),(R Z7219 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩,⟨⟨(R Z613 u80 80),(R Z5003 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),Z6030,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4314,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1002 24),Z5221,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1946,Z6494,Z1946,Z1946⟩,⟨(R u56 (R u24 Z2858 24) 56),(R Z7800 u104 104),(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4682 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1203 24),(R (R Z5400 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2249,Z6841,Z2249,Z2249⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z509,(R Z4888 u8 8),Z509,Z509⟩,⟨(R u91 Z1441 91),(R (R Z5635 u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2398 45),(R Z7324 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3652⟩,⟨⟨Z714,(R (R Z5055 u60 60) u124 124),Z714,Z714⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z7490,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨Z165,Z4370,Z165,Z165⟩,⟨Z1035,Z5261,Z1035,Z1035⟩,⟨(R u109 Z2110 109),(R Z6608 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7836,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4744 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R Z2289 u124 124),Z6873,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3357⟩,⟨⟨(R u91 Z548 91),Z4926,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1485 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2460 u16 16),(R (R Z7405 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5081,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,⟨(R u56 Z2647 56),Z7557,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4094,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6262 u104 104),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7587,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z174,(R Z4387 u102 102),Z174,Z174⟩,⟨(R Z1041 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2133 u97 97),(R Z6618 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3016⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4754 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨(R Z2294 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3384⟩,⟨⟨Z556,Z4936,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5778,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4162,Z35,Z35⟩,⟨Z930,Z5143,Z930,Z930⟩,⟨Z1835,(R (R Z6328 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u62 Z2751 62),(R Z7706 u104 104),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z192,Z4466,Z192,Z192⟩,⟨Z1139,Z5322,Z1139,Z1139⟩,⟨Z2180,(R (R Z6764 u16 16) u80 80),Z2180,Z2180⟩,Z3211⟩,⟨⟨Z460,(R Z4792 u8 8),Z460,Z460⟩,⟨(R u91 Z1388 91),Z5520,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2321 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R Z591 u16 16),Z4965,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5970 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2514 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z5203,Z991,Z991⟩,⟨(R Z1870 u104 104),Z6382,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2833 103),(R Z7745 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z276,(R Z4599 u102 102),Z276,Z276⟩,⟨Z1167,Z5367,Z1167,Z1167⟩,⟨(R u99 Z2223 99),Z6803,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u56 Z3272 56)⟩,⟨⟨Z498,(R (R (R Z4835 u8 8) u60 60) u124 124),Z498,Z498⟩,⟨(R u91 Z1411 91),(R (R Z5578 u60 60) u124 124),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7271 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5018 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6050,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4327,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),Z5229,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6540 u104 104),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u49 Z2902 49),(R Z7808 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z328,(R (R Z4726 u60 60) u124 124),Z328,Z328⟩,⟨(R u24 Z1212 24),(R (R Z5416 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2260,(R Z6856 u104 104),Z2260,Z2260⟩,Z3323⟩,⟨⟨Z525,Z4905,Z525,Z525⟩,⟨Z1450,(R (R Z5651 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7374 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3675⟩,⟨⟨Z722,Z5062,Z722,Z722⟩,⟨(R Z1654 u88 88),Z6146,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),Z7500,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4031 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4110 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R (R Z5099 u60 60) u124 124),Z894,Z894⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z6293 u16 16) u80 80),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7606 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z179,(R (R Z4410 u60 60) u124 124),Z179,Z179⟩,⟨(R u93 Z1077 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,Z6638,Z2152,Z2152⟩,Z3042⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4759 u8 8) u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,(R Z5474 u102 102),Z1335,Z1335⟩,⟨(R u45 Z2302 45),(R Z7011 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3424⟩,⟨⟨Z565,(R Z4943 u102 102),Z565,Z565⟩,⟨(R u93 Z1494 93),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7421 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4179 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R Z5158 u102 102),Z934,Z934⟩,⟨(R Z1839 u35 35),(R (R Z6340 u16 16) u80 80),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7711 u104 104),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5334,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2185,(R (R Z6782 u16 16) u80 80),Z2185,Z2185⟩,(R Z3237 u61 61)⟩,⟨⟨Z475,(R Z4799 u8 8),Z475,Z475⟩,⟨(R u91 Z1394 91),Z5537,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩,⟨⟨Z600,Z4974,Z600,Z600⟩,⟨(R u93 Z1527 93),Z5990,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4254,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z995 24),Z5209,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1925,Z6410,Z1925,Z1925⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7749,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z287,(R (R (R Z4610 u60 60) u102 102) u124 124),Z287,Z287⟩,⟨(R Z1195 u88 88),Z5377,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u99 Z2235 99),Z6813,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨Z502,(R (R (R Z4856 u8 8) u60 60) u124 124),Z502,Z502⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨(R (R Z2381 u102 102) u126 126),Z7287,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5028 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z6074,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4341,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1019,Z5236,Z1019,Z1019⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6552,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u62 Z2952 62),(R Z7813 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z332,(R Z4735 u8 8),Z332,Z332⟩,⟨(R Z1278 u27 27),(R (R Z5428 u60 60) u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2273,(R Z6862 u104 104),Z2273,Z2273⟩,Z3335⟩,⟨⟨(R u91 Z541 91),Z4910,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1465 u124 124),(R Z5720 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7387,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3710⟩,⟨⟨(R Z748 u16 16),Z5067,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6174 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z7546,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5112 u60 60) u124 124),Z908,Z908⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6306 u16 16) u80 80),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2714 113),Z7612,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,(R Z4435 u102 102),Z183,Z183⟩,⟨(R u24 Z1099 24),Z5306,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2159,Z6658,Z2159,Z2159⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z4775 u8 8) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R Z5491 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3434⟩,⟨⟨Z573,Z4952,Z573,Z573⟩,⟨(R u93 Z1499 93),Z5842,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u27 27),(R (R Z5180 u60 60) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u99 Z1848 99),(R (R Z6346 u16 16) u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2787,Z7723,Z2787,Z2787⟩⟩,⟨⟨Z244,(R (R Z4543 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1147 u88 88),Z5342,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R (R Z6787 u16 16) u80 80),Z2189,Z2189⟩,Z3259⟩,⟨⟨Z483,(R (R Z4804 u8 8) u102 102),Z483,Z483⟩,⟨(R u91 Z1401 91),(R Z5553 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2331 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3500⟩,⟨⟨Z607,Z4986,Z607,Z607⟩,⟨(R u93 Z1532 93),Z6006,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4291,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z5216,Z999,Z999⟩,⟨Z1940,Z6426,Z1940,Z1940⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7797 u104 104),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4662 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1199 u88 88),(R Z5384 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2244,(R Z6831 u104 104),Z2244,Z2244⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z506,(R (R Z4869 u8 8) u102 102),Z506,Z506⟩,⟨(R (R Z1438 u27 27) u60 60),(R Z5618 u102 102),(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u45 Z2386 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩,⟨⟨(R Z694 u16 16),Z5046,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z6090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4357 u60 60) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,Z5246,Z1029,Z1029⟩,⟨(R u56 Z2044 56),Z6566,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2992,Z7831,Z2992,Z2992⟩⟩,⟨⟨(R u103 Z336 103),(R Z4740 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5434 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2281,Z6868,Z2281,Z2281⟩,Z3352⟩,⟨⟨Z545,Z4921,Z545,Z545⟩,⟨(R u29 Z1475 29),Z5738,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2457 u16 16),(R (R Z7401 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3718⟩,⟨⟨(R Z774 u80 80),Z5073,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z7553,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4139,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R (R Z5124 u60 60) u124 124),Z923,Z923⟩,⟨Z1831,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1831,Z1831⟩,⟨Z2734,Z7622,Z2734,Z2734⟩⟩,⟨⟨Z187,Z4447,Z187,Z187⟩,⟨Z1120,Z5317,Z1120,Z1120⟩,⟨Z2175,Z6743,Z2175,Z2175⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u65 Z447 65),(R Z4785 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z5507 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R Z7129 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩,⟨⟨Z580,(R Z4957 u102 102),Z580,Z580⟩,⟨(R u29 Z1503 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z5193,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1858,Z6358,Z1858,Z1858⟩,⟨(R u103 Z2827 103),(R Z7741 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z267,(R (R Z4577 u60 60) u124 124),Z267,Z267⟩,⟨(R u24 Z1153 24),(R (R Z5349 u60 60) u124 124),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2212,(R (R Z6792 u16 16) u80 80),Z2212,Z2212⟩,Z3264⟩,⟨⟨Z491,(R (R Z4817 u8 8) u102 102),Z491,Z491⟩,⟨(R u91 Z1407 91),(R (R Z5569 u60 60) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7249 u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3555⟩,⟨⟨(R Z614 u80 80),Z5006,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),Z6034,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4317,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,Z5222,Z1003,Z1003⟩,⟨Z1947,(R Z6502 u104 104),Z1947,Z1947⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7802 u104 104),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z300,(R (R Z4683 u60 60) u124 124),Z300,Z300⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5403,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2251,Z6842,Z2251,Z2251⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z510,(R (R (R Z4891 u8 8) u60 60) u124 124),Z510,Z510⟩,⟨(R u91 Z1442 91),(R (R Z5640 u60 60) u124 124),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2409 109),(R Z7345 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3653⟩,⟨⟨(R Z718 u80 80),Z5057,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u24 Z1624 24),Z6118,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2579 49),Z7494,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4378,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1036 u88 88),Z5262,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6610 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2996 u124 124),Z7843,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4748 u8 8) u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1311,(R (R Z5440 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2290,Z6874,Z2290,Z2290⟩,Z3372⟩,⟨⟨(R u91 Z550 91),(R Z4928 u102 102),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1486 93),Z5746,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2461 u16 16),(R (R Z7406 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5082,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6218,Z1737,Z1737⟩,⟨(R Z2652 u60 60),Z7561,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4095,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5089,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u97 97),Z6270,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2677 u120 120),(R Z7589 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z175,Z4402,Z175,Z175⟩,⟨(R u29 Z1044 29),(R Z5278 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2136,(R Z6620 u104 104),Z2136,Z2136⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4755 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1327,(R (R Z5461 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3385⟩,⟨⟨(R u91 Z557 91),Z4937,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1491 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),(R (R Z7417 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,(R (R Z5145 u60 60) u124 124),Z931,Z931⟩,⟨Z1836,(R (R Z6330 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u62 Z2754 62),(R Z7707 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z193,Z4467,Z193,Z193⟩,⟨Z1140,(R (R Z5324 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2182,(R Z6771 u104 104),Z2182,Z2182⟩,(R Z3232 u61 61)⟩,⟨⟨Z465,(R Z4793 u8 8),Z465,Z465⟩,⟨(R u91 Z1390 91),(R Z5533 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2322 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z593,Z4968,Z593,Z593⟩,⟨(R u29 Z1508 29),Z5974,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4242 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R (R Z5205 u60 60) u124 124),Z992,Z992⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6386,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2835 u120 120),(R Z7746 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z281,(R Z4602 u102 102),Z281,Z281⟩,⟨Z1186,Z5368,Z1186,Z1186⟩,⟨(R u99 Z2224 99),Z6808,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u56 Z3273 56)⟩,⟨⟨Z499,(R Z4837 u8 8),Z499,Z499⟩,⟨(R u91 Z1412 91),(R (R Z5585 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2356 109),Z7278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5023 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6058,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2551 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4331,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),Z5230,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6542,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2921 113),(R Z7809 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z329,(R (R Z4727 u60 60) u124 124),Z329,Z329⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5420,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2269,(R Z6857 u104 104),Z2269,Z2269⟩,Z3327⟩,⟨⟨Z530,Z4906,Z530,Z530⟩,⟨Z1451,(R (R Z5714 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2420 109),(R Z7376 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3677⟩,⟨⟨(R Z745 u16 16),Z5063,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1655 u80 80),Z6154,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z7516,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4037 u8 8) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4111 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z5104,Z904,Z904⟩,⟨(R u99 Z1800 99),(R (R Z6294 u16 16) u80 80),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2682 49),(R Z7607 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z180,(R (R Z4411 u60 60) u124 124),Z180,Z180⟩,⟨(R u93 Z1082 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,Z6649,Z2156,Z2156⟩,(R u91 Z3043 91)⟩,⟨⟨Z406,(R (R (R Z4765 u8 8) u60 60) u124 124),Z406,Z406⟩,⟨Z1344,(R Z5475 u102 102),Z1344,Z1344⟩,⟨(R u45 Z2303 45),(R Z7013 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3427⟩,⟨⟨Z567,Z4947,Z567,Z567⟩,⟨(R u93 Z1495 93),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R (R Z5162 u60 60) u102 102) u124 124),Z936,Z936⟩,⟨(R Z1840 u35 35),(R (R Z6342 u16 16) u80 80),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7717,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4535,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z5335,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2186,(R (R Z6783 u16 16) u80 80),Z2186,Z2186⟩,Z3242⟩,⟨⟨Z476,(R Z4800 u8 8),Z476,Z476⟩,⟨(R u91 Z1395 91),(R (R Z5539 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2328 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3493⟩,⟨⟨Z601,(R (R Z4976 u60 60) u124 124),Z601,Z601⟩,⟨(R u93 Z1528 93),(R Z5998 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2522,Z2522⟩,Z3857⟩⟩,⟨⟨⟨Z88,Z4258,Z88,Z88⟩,⟨(R u24 Z996 24),Z5211,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1928,(R Z6418 u104 104),Z1928,Z1928⟩,⟨(R u56 (R u24 Z2849 24) 56),Z7751,(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩,⟨⟨Z290,(R (R (R Z4611 u60 60) u102 102) u124 124),Z290,Z290⟩,⟨(R Z1196 u88 88),(R (R Z5379 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,Z6815,Z2238,Z2238⟩,(R u62 Z3280 62)⟩,⟨⟨Z503,(R Z4858 u8 8),Z503,Z503⟩,⟨Z1427,(R (R Z5605 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2382,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2382,Z2382⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5039 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6078,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2555 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z3963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4343,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1023,(R Z5238 u102 102),Z1023,Z1023⟩,⟨(R (R u103 Z2027 103) u104 104),Z6554,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 Z2965 62),Z7818,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4736 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5430,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2275,Z6863,Z2275,Z2275⟩,Z3337⟩,⟨⟨Z542,(R Z4912 u102 102),Z542,Z542⟩,⟨(R u29 Z1468 29),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),Z7388,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3712⟩,⟨⟨(R Z771 u80 80),Z5068,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6178,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7547,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z5114,Z920,Z920⟩,⟨Z1818,(R (R Z6308 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7617,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z184,Z4442,Z184,Z184⟩,⟨(R u24 Z1107 24),(R (R Z5311 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2164,Z6674,Z2164,Z2164⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5496 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨Z574,Z4953,Z574,Z574⟩,⟨Z1500,(R (R Z5844 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4195,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z5182,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u99 Z1852 99),(R (R Z6348 u16 16) u80 80),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u56 Z2796 56),Z7726,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z247,Z4551,Z247,Z247⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨Z2199,(R (R Z6788 u16 16) u80 80),Z2199,Z2199⟩,Z3260⟩,⟨⟨Z486,(R (R (R Z4810 u8 8) u60 60) u124 124),Z486,Z486⟩,⟨(R u91 Z1403 91),(R Z5554 u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3505⟩,⟨⟨Z611,(R (R Z4988 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1534 93),Z6012,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4294,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1000 24),Z5217,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1943,Z6430,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2855 24) 56),(R Z7798 u104 104),(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4663 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1200,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1200,Z1200⟩,⟨Z2246,Z6834,Z2246,Z2246⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z507,(R (R (R (R Z4873 u8 8) u60 60) u102 102) u124 124),Z507,Z507⟩,⟨(R Z1439 u60 60),(R Z5620 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2394 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3633⟩,⟨⟨(R Z695 u16 16),(R (R Z5048 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1594 93),Z6106,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R (R Z7486 u16 16) u80 80),Z2574,Z2574⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4358 u60 60) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1030,Z5258,Z1030,Z1030⟩,⟨(R u56 Z2047 56),(R Z6602 u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7833,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4741 u8 8),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5436,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2283,Z6869,Z2283,Z2283⟩,Z3353⟩,⟨⟨(R u91 Z546 91),Z4922,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5740 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2458 u16 16),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3719⟩,⟨⟨Z776,Z5075,Z776,Z776⟩,⟨Z1734,(R Z6202 u104 104),Z1734,Z1734⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7554,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5139 u102 102),Z924,Z924⟩,⟨Z1832,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1832,Z1832⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7623,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z189,Z4451,Z189,Z189⟩,⟨Z1127,(R Z5318 u102 102),Z1127,Z1127⟩,⟨Z2176,(R (R Z6749 u16 16) u80 80),Z2176,Z2176⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u65 Z452 65),(R Z4786 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5515,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z7145 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨Z581,Z4960,Z581,Z581⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5867 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4219 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨Z2828,(R Z7742 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4579 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1154 24),Z5351,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2213 u35 35),Z6796,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u62 (R u56 Z3266 56) 62)⟩,⟨⟨Z492,(R Z4819 u8 8),Z492,Z492⟩,⟨(R u91 Z1408 91),Z5571,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2336 45),(R Z7267 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3566⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨(R u29 Z1557 29),Z6038,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z5224,Z1004,Z1004⟩,⟨Z1948,Z6506,Z1948,Z1948⟩,⟨(R u56 (R u24 Z2860 24) 56),(R Z7803 u104 104),(R u56 (R u24 Z2860 24) 56),(R u56 (R u24 Z2860 24) 56)⟩⟩,⟨⟨Z314,Z4691,Z314,Z314⟩,⟨(R u24 Z1206 24),Z5407,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2253,Z6843,Z2253,Z2253⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z511,(R (R (R Z4895 u8 8) u60 60) u124 124),Z511,Z511⟩,⟨(R u91 Z1444 91),Z5642,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7354 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3654⟩,⟨⟨(R Z719 u80 80),Z5058,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),Z6130,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2586 49),Z7495,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4382,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1037 u88 88),Z5263,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6612 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z347,(R Z4750 u8 8),Z347,Z347⟩,⟨Z1315,(R Z5455 u102 102),Z1315,Z1315⟩,⟨(R Z2291 u124 124),Z6875,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3373⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨(R u93 Z1487 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2467,(R (R Z7408 u16 16) u80 80),Z2467,Z2467⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5083,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,(R (R Z6234 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2664,Z7565,Z2664,Z2664⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6276,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2678 u124 124),Z7591,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z176,Z4403,Z176,Z176⟩,⟨(R u93 Z1070 93),(R Z5279 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R Z6624 u104 104),Z2150,Z2150⟩,Z3037⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4757 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1328,(R Z5464 u102 102),Z1328,Z1328⟩,⟨(R u45 Z2299 45),Z6952,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨(R u91 Z558 91),Z4939,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1492 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7418 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4171,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z5147,Z932,Z932⟩,⟨Z1837,(R (R Z6332 u16 16) u80 80),Z1837,Z1837⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7708 u104 104),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z194,(R Z4519 u102 102),Z194,Z194⟩,⟨Z1141,Z5326,Z1141,Z1141⟩,⟨Z2183,(R (R Z6779 u16 16) u80 80),Z2183,Z2183⟩,(R Z3234 u61 61)⟩,⟨⟨Z471,(R (R (R Z4796 u8 8) u60 60) u124 124),Z471,Z471⟩,⟨(R u91 Z1391 91),Z5535,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2323 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z595,Z4969,Z595,Z595⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5978,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2517 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4243 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z5207,Z993,Z993⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6390,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2843 56),(R Z7747 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z284,(R Z4603 u102 102),Z284,Z284⟩,⟨Z1187,(R (R Z5370 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2225,(R Z6810 u104 104),Z2225,Z2225⟩,Z3274⟩,⟨⟨Z500,(R (R Z4850 u8 8) u102 102),Z500,Z500⟩,⟨Z1413,(R Z5599 u102 102),Z1413,Z1413⟩,⟨(R u109 Z2359 109),Z7280,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5024 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z6062,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4334 u102 102),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1009,(R (R Z5232 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u103 Z2019 103),Z6546,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2942,(R Z7811 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z330 103),(R Z4733 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5422 u102 102),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2270,(R Z6858 u104 104),Z2270,Z2270⟩,Z3331⟩,⟨⟨(R Z536 u27 27),Z4907,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1453,(R Z5718 u102 102),Z1453,Z1453⟩,⟨(R u109 Z2421 109),Z7380,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3707⟩,⟨⟨(R Z746 u16 16),(R Z5064 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6156,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7517,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,(R (R (R Z4038 u8 8) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4119,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R Z5106 u102 102),Z906,Z906⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z6296 u16 16) u80 80),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2708 113),(R Z7608 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z181,Z4427,Z181,Z181⟩,⟨Z1091,Z5302,Z1091,Z1091⟩,⟨Z2157,Z6652,Z2157,Z2157⟩,(R u91 Z3044 91)⟩,⟨⟨(R u1 Z408 1),(R Z4767 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5476 u102 102),Z1347,Z1347⟩,⟨(R u45 Z2306 45),Z7017,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3430⟩,⟨⟨Z568,(R (R Z4949 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1496 93),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4187,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u27 27),(R Z5164 u102 102),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u99 Z1846 99),(R (R Z6344 u16 16) u80 80),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7718,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4541 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5339,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2187,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2187,Z2187⟩,Z3246⟩,⟨⟨Z477,(R Z4802 u8 8),Z477,Z477⟩,⟨(R u91 Z1396 91),(R (R Z5548 u60 60) u124 124),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2329,(R (R Z7196 u16 16) u80 80),Z2329,Z2329⟩,Z3495⟩,⟨⟨Z605,Z4978,Z605,Z605⟩,⟨(R u93 Z1529 93),(R Z6000 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4261,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z5213 u102 102),Z997,Z997⟩,⟨Z1936,(R Z6420 u104 104),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7758,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z294,(R Z4619 u102 102),Z294,Z294⟩,⟨(R Z1197 u88 88),Z5381,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2242,Z6817,Z2242,Z2242⟩,(R u56 Z3284 56)⟩,⟨⟨Z504,(R (R Z4859 u8 8) u102 102),Z504,Z504⟩,⟨Z1430,(R (R Z5614 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3618⟩,⟨⟨Z671,Z5041,Z671,Z671⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6082,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2556 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨Z1024,Z5242,Z1024,Z1024⟩,⟨Z2041,Z6558,Z2041,Z2041⟩,⟨(R Z2970 u60 60),Z7822,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z334,(R Z4737 u8 8),Z334,Z334⟩,⟨(R u93 Z1286 93),Z5432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2277,Z6864,Z2277,Z2277⟩,Z3339⟩,⟨⟨Z543,(R (R Z4918 u60 60) u124 124),Z543,Z543⟩,⟨(R u29 Z1471 29),Z5732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R (R Z7398 u16 16) u80 80),Z2435,Z2435⟩,Z3715⟩,⟨⟨(R Z772 u80 80),(R (R Z5070 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6182,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z7551,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R Z5118 u102 102),Z921,Z921⟩,⟨Z1829,(R (R Z6309 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2726 113),Z7618,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z185,Z4443,Z185,Z185⟩,⟨(R u24 Z1108 24),Z5313,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2166,Z6690,Z2166,Z2166⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z441 65),(R Z4783 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5500 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨Z575,Z4955,Z575,Z575⟩,⟨(R u29 Z1501 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4203,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z970 91),(R (R Z5184 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u99 Z1853 99),Z6350,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2802,Z7729,Z2802,Z2802⟩⟩,⟨⟨Z256,Z4563,Z256,Z256⟩,⟨(R u24 Z1149 24),Z5346,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2210 u35 35),(R (R Z6789 u16 16) u80 80),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3261⟩,⟨⟨Z488,(R Z4812 u8 8),Z488,Z488⟩,⟨(R u91 Z1404 91),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2333 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨(R Z612 u80 80),Z4990,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4302 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1945,Z6434,Z1945,Z1945⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7799 u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4671,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1202 24),(R Z5389 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2247,(R Z6840 u104 104),Z2247,Z2247⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z508,(R (R (R Z4886 u8 8) u60 60) u124 124),Z508,Z508⟩,⟨(R u91 Z1440 91),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2395 45),(R (R Z7306 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3639⟩,⟨⟨Z696,Z5050,Z696,Z696⟩,⟨(R u93 Z1595 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2576 49),(R (R Z7487 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4359 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1031,(R Z5259 u102 102),Z1031,Z1031⟩,⟨(R u45 Z2084 45),(R Z6606 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7834,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4742 u8 8) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),Z5437,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2286,Z6871,Z2286,Z2286⟩,Z3355⟩,⟨⟨Z547,Z4923,Z547,Z547⟩,⟨(R u93 Z1484 93),Z5742,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u16 16),(R (R Z7404 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3724⟩,⟨⟨Z830,Z5077,Z830,Z830⟩,⟨Z1735,Z6206,Z1735,Z1735⟩,⟨Z2628,Z7556,Z2628,Z2628⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5141,Z926,Z926⟩,⟨Z1833,(R (R Z6321 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7689 u104 104),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z190,(R (R Z4458 u60 60) u124 124),Z190,Z190⟩,⟨Z1128,Z5320,Z1128,Z1128⟩,⟨Z2177,(R Z6756 u104 104),Z2177,Z2177⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z455,(R Z4789 u8 8),Z455,Z455⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7148 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z585,Z4961,Z585,Z585⟩,⟨(R u29 Z1505 29),Z5954,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4227,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z5195,Z989,Z989⟩,⟨Z1860,Z6374,Z1860,Z1860⟩,⟨(R u103 Z2830 103),(R Z7743 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z270 u8 8),Z4587,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1155 24),(R Z5364 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u99 Z2217 99),Z6799,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u62 Z3267 62)⟩,⟨⟨Z496,(R (R (R Z4823 u8 8) u60 60) u124 124),Z496,Z496⟩,⟨(R u91 Z1409 91),(R (R Z5574 u60 60) u124 124),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7269 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3582⟩,⟨⟨(R Z616 u80 80),(R (R Z5009 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R (R Z7473 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4319,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z5226 u102 102),Z1005,Z1005⟩,⟨Z1949,Z6518,Z1949,Z1949⟩,⟨(R u56 Z2861 56),(R Z7804 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z317,(R (R Z4698 u60 60) u124 124),Z317,Z317⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5409 u60 60) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2255,Z6845,Z2255,Z2255⟩,Z3317⟩,⟨⟨Z512,(R (R (R Z4902 u8 8) u60 60) u124 124),Z512,Z512⟩,⟨(R u91 Z1445 91),(R (R Z5644 u60 60) u124 124),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2411 109),(R Z7370 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3671⟩,⟨⟨(R Z720 u80 80),Z5059,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1645,(R Z6138 u104 104),Z1645,Z1645⟩,⟨(R u49 Z2588 49),Z7496,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4011 u8 8)⟩⟩,⟨⟨⟨Z172,Z4383,Z172,Z172⟩,⟨(R Z1038 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6614 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨Z380,(R Z4752 u8 8),Z380,Z380⟩,⟨Z1321,Z5457,Z1321,Z1321⟩,⟨(R Z2292 u124 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3375⟩,⟨⟨(R u91 Z554 91),Z4932,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1488 93),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2473,(R (R Z7409 u16 16) u80 80),Z2473,Z2473⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5085 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6238,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2670,Z7578,Z2670,Z2670⟩,Z4083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26454 ok26454)
