import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860456) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 1144026463994478632) (lf 1482805) (lf 1482805)) (node (lf 1549287205854937160) (lf 138554572243056) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975031351) (lf 1044925280483475492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13490004103) (lf 117658683621440) (lf 13490004103) (lf 13490004103)) (node (lf 1564843) (lf 810743596881182766) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 140754333909014) (lf 1892515) (lf 1892515)) (node (lf 3449251) (lf 8707908139066776682552) (lf 3449251) (lf 3449251))) (node (node (lf 12349259912) (lf 131948912312387) (lf 12349259912) (lf 12349259912)) (node (lf 48933703852103) (lf 1080962874132398132) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 17181925464) (lf 15906726091) (lf 15906726091)) (lf 3195205)) (node (node (lf 11745452171) (lf 1135007169977434128) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 7822338331533634011208) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946257) (lf 9003056017858387312648) (lf 62129856946257) (lf 62129856946257)) (lf 3449251))) (node (node (node (lf 1204363) (lf 1080971124496269356) (lf 1204363) (lf 1204363)) (node (lf 1098981675520925874) (lf 1144052852273938472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1044926379995103270) (lf 1040507) (lf 1040507))) (node (node (lf 13758472331) (lf 1080973874818842696) (lf 13758472331) (lf 13758472331)) (node (lf 1548461) (lf 900815589428756526) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 138002669371472) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 9076861041537218084932) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 9371846809433940754486) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 792710509358055432) (lf 139104396091627) (lf 139104396091627)) (lf 3178833)) (node (node (lf 103915728511141) (lf 954875276826345488) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948553) (lf 9372026963314640552008) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 936845489046421518) (lf 132507057856721) (lf 132507057856721)) (lf 10939072528))) (node (node (node (lf 9463472261) (lf 95668451147822) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 963864884029161516) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 1044942877501489220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 44531361898505) (lf 1080976071694614604) (lf 44531361898505) (lf 44531361898505)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 1153056758496673872) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682161262724) (lf 138546786926608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663115) (lf 138550679928886) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 1153012773199069192) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375457)) (node (node (lf 1360112928808026126) (lf 1144052852273938448) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 64327135043605) (lf 1144026463994642508) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 96767090294806) (lf 7986913395) (lf 7986913395)) (lf 131948912074768))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348696) (lf 138004547862548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 1099005864239333480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3691175955) (lf 14228676692) (lf 3691175955) (lf 3691175955)) (node (lf 117111747289221) (lf 9371765743541136310324) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807456308923179341512744) (lf 138004547862598) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391797)) (node (node (lf 22542605918217) (lf 1080959575597105168) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 116554675683392) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735783) (lf 7674728314962298044424) (lf 140203907735783) (lf 140203907735783)) (lf 3244397)) (node (node (lf 8781505959783715651726) (lf 6442975272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 139652204838996) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461525) (lf 140749300858916) (lf 139104664461525) (lf 139104664461525)) (lf 109962102112296)))) (node (node (node (node (lf 548871) (lf 878297596391964716) (lf 548871) (lf 548871)) (node (lf 64325255864357) (lf 1135023662652096552) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 1130480481410842632) (lf 761939) (lf 761939)) (node (lf 135805995245751) (lf 9076861023945032040484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1006739467) (lf 131952334995520) (lf 1006739467) (lf 1006739467)) (node (lf 2056363) (lf 819750796135940142) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 9003083065844430651448) (lf 3383707) (lf 3383707))) (node (node (lf 14765490316) (lf 786499) (lf 14765490316) (lf 14765490316)) (node (lf 57729259986953) (lf 131953475846196) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 1130538761970434152) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)) (node (node (lf 59926403964965) (lf 116553870213136) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 112163608428616) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527921232) (lf 792711609138135052) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3391869))) (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1130481581190922252) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 882806693846089784) (lf 2056427) (lf 2056427))) (node (node (lf 918828891447050372) (lf 1135017070347386952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325175) (lf 7896125293534955274286) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 138004548419692) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 140751447654470) (lf 3277077) (lf 3277077))) (node (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (node (lf 114362699776136) (lf 9371864823832450269238) (lf 114362699776136) (lf 114362699776136)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725)) (lf 3359063)) (node (node (lf 130304007577741) (lf 1144026463994478608) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 936838887815544852) (lf 132507057660081) (lf 132507057660081)) (lf 98966985670672))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 7527172396562072010796) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 137998239318030) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884832141406) (lf 127555160834118) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1225023080250851336) (lf 13691805772) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 55531042086981) (lf 11677728814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 138001863196740) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 140753326932056) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 900814488306286608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 109957605818432) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 936845488643768328) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 105015240155303) (lf 900815587817930792) (lf 105015240155303) (lf 105015240155303)) (node (lf 134704470319301) (lf 138552156323916) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 9076861016248450646038) (lf 16577880275) (lf 16577880275)) (lf 1597456))) (node (node (node (lf 10134610055) (lf 963870386754863158) (lf 10134610055) (lf 10134610055)) (node (lf 1405154423445291048) (lf 117659287601196) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 843877) (lf 17181925396) (lf 843877) (lf 843877)) (node (lf 17249059068) (lf 140753461706862) (lf 17249059068) (lf 17249059068))) (node (node (lf 10256777044238822162438) (lf 1144030864524427348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670170696942895236) (lf 900818887963639860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 17181925446) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)) (node (node (lf 57727112241161) (lf 819754091852234768) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 1144030862041055296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735727) (lf 936823494653034504) (lf 140203907735727) (lf 140203907735727)) (lf 3260783)) (node (node (lf 11879694508) (lf 954873077803057192) (lf 11879694508) (lf 11879694508)) (node (lf 135804653068439) (lf 1135024762163822678) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135041812513980628) (lf 8707691955289546227748) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 116559171977256)))) (node (node (node (node (lf 1138821) (lf 918841537910636588) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 1135024762163740712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007711) (lf 138000521560072) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 1044931881714122790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13624254603) (lf 1597504) (lf 13624254603) (lf 13624254603)) (node (lf 4362575917) (lf 963865983540789294) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1130531060959739942) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1044942872669372484) (lf 3326217) (lf 3326217))) (node (node (lf 19193905166) (lf 138551552344160) (lf 19193905166) (lf 19193905166)) (node (lf 57730333745221) (lf 9372080995515052818484) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722662989) (lf 1130538762238869612) (lf 62129722662989) (lf 62129722662989)) (lf 3293511)) (node (node (lf 11068532865973856059428) (lf 524304) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843418129) (lf 8855392028460266979400) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107185) (lf 140749300662284) (lf 132507192107185) (lf 132507192107185)) (lf 3539325))) (node (node (node (lf 1409359877) (lf 810743601377476654) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 810742497369554988) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 1130504670935449612) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 1044936280431722552) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154255887) (lf 954875276826345539) (lf 3154255887) (lf 3154255887)) (node (lf 175926223011896) (lf 9298077843139431333934) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 17181925552) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 1108015258624950342) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 98959536488464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249731208) (lf 963870382258569270) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091597) (lf 738665111585325064) (lf 139104396091597) (lf 139104396091597)) (lf 3277145)) (node (node (lf 8707655931444491223180) (lf 1144030862041055248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 9298113888429124780108) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 17181310996) (lf 141303419117745) (lf 141303419117745)) (lf 10939269136))) (node (node (node (lf 1543577607) (lf 1135014320159031342) (lf 1543577607) (lf 1543577607)) (node (lf 135801968320663) (lf 9298059827641410191404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1040479) (lf 137999849668628) (lf 1040479) (lf 1040479)) (node (lf 141304358953151) (lf 1107999869354557520) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 115460667523219) (lf 1144026466477916236) (lf 115460667523219) (lf 115460667523219)) (node (lf 97926681079912863791333380) (lf 9298239972726016966702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 1153055660595642472) (lf 3326251) (lf 3326251))) (node (node (lf 127005875364007) (lf 1080958476085461008) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 1144024264971190336) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 140749300629512) (lf 69826438324271) (lf 69826438324271)) (lf 3228003)) (node (node (lf 131404458762415) (lf 900818886352863272) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283858) (lf 9298122900026426048596) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 7674593222366639472676) (lf 2007157) (lf 2007157)) (lf 138551552344080))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (node (lf 1007677) (lf 1135001672419639340) (lf 1007677) (lf 1007677)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 8560172056890246201400) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 1080981565829988419) (lf 14429642887) (lf 14429642887)) (node (lf 12027736542807803314182) (lf 8855355988668131672116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 1130534362313244752) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425)) (node (node (lf 57728185999369) (lf 1080962874132037648) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040845521) (lf 131948912312384) (lf 16040845521) (lf 16040845521)) (node (lf 16040943791) (lf 936823495189987336) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 135254360342678) (lf 138552827412566) (lf 135254360342678) (lf 135254360342678)) (node (lf 9298262528114529304756) (lf 936838887815823396) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 117660831105064)))) (node (node (node (node (lf 1138823) (lf 94568939520044) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 139646433230888) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 1130517864806744072) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 9002839861568947552294) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 1135002771931004974) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 101166881923128) (lf 7852630117) (lf 7852630117)) (node (lf 3326223) (lf 1153035866970128452) (lf 3326223) (lf 3326223))) (node (node (lf 352291) (lf 16107724912) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 12214337590) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 140754334629998) (lf 68726792429645) (lf 68726792429645)) (lf 3391821)) (node (node (lf 97318390292645) (lf 954873077803057168) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 13422559304) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 7674584203072756809742) (lf 141303419363537) (lf 141303419363537)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 918841538044854318) (lf 4630618117) (lf 4630618117)) (node (lf 11437512781245968695334) (lf 7379517379178834346028) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 140749837828152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222791) (lf 112161125564492) (lf 11745222791) (lf 11745222791)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 138001058037816) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 1153049061915164752) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 116553870016528) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679563) (lf 1135007169977778230) (lf 1679563) (lf 1679563)) (node (lf 139104127590573) (lf 792724803009429512) (lf 139104127590573) (lf 139104127590573)) (lf 3391835)) (node (node (lf 1433647) (lf 1135039055815114768) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 117661435084876) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 140753326931988) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 117658683621392))) (node (node (node (lf 2617368583) (lf 98966986031156) (lf 2617368583) (lf 2617368583)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018385) (lf 16844898324) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106334) (lf 130853695766616) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1243039680132456466) (lf 116554675683395) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 112713432342661) (lf 9372080992216517935150) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996326) (lf 140754334285892) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359023) (lf 1153056760375722092) (lf 3359023) (lf 3359023))) (node (node (lf 1035923583015338118) (lf 95661806960656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 1080976068271767616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584177088541540398) (lf 8707691939896383438856) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3211625)) (node (node (lf 131403384938639) (lf 900819985864507432) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 131955623329876) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 828759099465728036) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 94568939094056))) (node (node (node (lf 9740205138888510980100) (lf 1144014371850010678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548467) (lf 9372026947921477763116) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1153035866164822072) (lf 3285391) (lf 3285391))) (node (node (lf 1237129) (lf 1135024762163740739) (lf 1237129) (lf 1237129)) (node (lf 44535120453701) (lf 954862083492184116) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 138004279394392) (lf 7449976939) (lf 7449976939)) (lf 3506497)) (node (node (lf 90068884478223274941366282) (lf 100059853537296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845455) (lf 1135039055815114816) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 1044909887320686600) (lf 17114718383) (lf 17114718383)) (lf 3195253)) (node (node (lf 16308936883) (lf 112156629106728) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 1144046255204073568) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 8781587017975575740452) (lf 69826975260727) (lf 69826975260727)) (lf 131954482479144))))) (node (node (node (node (node (lf 90117) (lf 138551552344104) (lf 90117) (lf 90117)) (node (lf 64324987412517) (lf 963886874261880872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054346977352) (lf 139654083887216) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13798700558169410289718) (lf 140748494929956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13490004101) (lf 117653516083264) (lf 13490004101) (lf 13490004101)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 140754334023716) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 9003056044246666379320) (lf 3482023) (lf 3482023))) (node (node (lf 1548429) (lf 131954482479200) (lf 1548429) (lf 1548429)) (node (lf 44535120453641) (lf 12080382004) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1130533264412213352) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 15772016811) (lf 1144014369366392848) (lf 15772016811) (lf 15772016811)) (node (lf 130856783577230) (lf 7896125307828606435400) (lf 130856783577230) (lf 130856783577230)) (node (lf 62129856913489) (lf 1153049057083326472) (lf 62129856913489) (lf 62129856913489)) (lf 3187075))) (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 1098979476296319140) (lf 7379481350381815316524) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 140748629147686) (lf 2072827) (lf 2072827))) (node (node (lf 11610988677) (lf 13422362691) (lf 11610988677) (lf 11610988677)) (node (lf 16980091053) (lf 109962840309806) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 11812167768) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 1153051260133146692) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 7822338321638029361206) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 792711608869699592) (lf 132507057873101) (lf 132507057873101)) (lf 3211601)) (node (node (lf 97318390243469) (lf 1080976068271767568) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 138551887888456) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 96766553423886) (lf 132507057856689) (lf 132507057856689)) (lf 94568939094032))) (node (node (node (lf 11074084997) (lf 95663954616366) (lf 11074084997) (lf 11074084997)) (node (lf 135802505339063) (lf 94564442964012) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810637) (lf 1130494775464869902) (lf 1810637) (lf 1810637)) (node (lf 9445872513899808129212) (lf 140750643134532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 44531361882121) (lf 1080976073842098252) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 1099005860212703320) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 139646432772112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368015970476) (lf 828759097586679816) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408225)) (node (node (lf 1360147563759878158) (lf 900814488306286632) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102762974726248130400632900) (lf 131955086458956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1098975076168925206) (lf 16577896691) (lf 16577896691)) (lf 286736))) (node (node (node (lf 9597689991) (lf 1144013272338382900) (lf 9597689991) (lf 9597689991)) (node (lf 31339772813353) (lf 9371900847131911159852) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 138004682096660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002353) (lf 140753059053672) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5838659603) (lf 1135023665269669972) (lf 5838659603) (lf 5838659603)) (node (lf 8412670172896167502018) (lf 98962489475124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 138004682096710) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359031)) (node (node (lf 57727112241189) (lf 11677319184) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 1080980466318344256) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 882780299661443080) (lf 16175194343) (lf 16175194343)) (lf 3162479)) (node (node (lf 8781505959783715618958) (lf 524328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 9372081013107238862932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 7231952429390097743908) (lf 139104664461493) (lf 139104664461493)) (lf 109964249595944)))) (node (node (node (node (lf 286739) (lf 819749701120606252) (lf 286739) (lf 286739)) (node (lf 64325255864341) (lf 1144030862041055272) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 140204310323415) (lf 828759099599945766) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5033287691) (lf 524323) (lf 5033287691) (lf 5033287691)) (node (lf 1126004373065187498) (lf 100067235512366) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 137999849930790) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 1153055657374416952) (lf 3178761) (lf 3178761))) (node (node (lf 19193315342) (lf 1597536) (lf 19193315342) (lf 19193315342)) (node (lf 48933703852101) (lf 9372026952319524274228) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792478797) (lf 140754334580840) (lf 68726792478797) (lf 68726792478797)) (lf 3211591)) (node (node (lf 59926403964941) (lf 117653516058640) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9371864833728054919240) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 7674584201973245181964) (lf 132507192107241) (lf 132507192107241)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 1135001672419401772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967398977738) (lf 137998104690700) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2072701) (lf 101166881488952) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 918829987938271278) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 138004682637422) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 127550328864838) (lf 3211543) (lf 3211543))) (node (node (lf 29140078338053) (lf 1144052854756982908) (lf 29140078338053) (lf 29140078338053)) (node (lf 1044949476249731208) (lf 954863183003811894) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091621) (lf 792723703497785352) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 103915460010125) (lf 1080980466318344208) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 954875277631717452) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314385) (lf 101166881374228) (lf 141303419314385) (lf 141303419314385)) (lf 100066497314832))) (node (node (node (lf 13221798021) (lf 11677491246) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418983) (lf 7822320301741961707564) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1130533258372415502) (lf 794719) (lf 794719)) (node (lf 1720444884832075870) (lf 114361021169744) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1225023080250834952) (lf 1135019267223158860) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412128261) (lf 1135002771931267118) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1130517868833275972) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 140753863868504) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120682653817520134) (lf 918828887084204048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1080973869248479296) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 96766150770696) (lf 69826572574827) (lf 69826572574827)) (lf 3539297)) (node (node (lf 97318524477583) (lf 95663954444328) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 139651667968076) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 1153055655092715542) (lf 16577880243) (lf 16577880243)) (lf 138546786885648))) (node (node (node (lf 11208351879) (lf 100066497658934) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 9371909854331165917228) (lf 12416639157) (lf 12416639157)) (node (lf 827459) (lf 1130494776001740822) (lf 827459) (lf 827459)) (node (lf 141304291885296) (lf 140753864360052) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 138002668650576) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 31338833158153) (lf 98960341893136) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 1080981565829988416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 74772696842248) (lf 16175194287) (lf 16175194287)) (lf 3285391)) (node (node (lf 131953275027628) (lf 963880277192015912) (lf 131953275027628) (lf 131953275027628)) (node (lf 135254830145746) (lf 1144031961552781398) (lf 135254830145746) (lf 135254830145746)) (node (lf 1135041812513980596) (lf 1153022670682914852) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 116561319460904)))) (node (node (node (node (lf 1204357) (lf 954857684640227372) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 131948912312360) (lf 101716973740197) (lf 101716973740197)) (node (lf 680011) (lf 1130504670667014152) (lf 680011) (lf 680011)) (node (lf 1144050111280365782) (lf 1098975077242667046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11476787339) (lf 138549404860480) (lf 11476787339) (lf 11476787339)) (node (lf 8389140541) (lf 95663954591790) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1130533259983028262) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 140750642266180) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 139648916504672) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 900819985864589366) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 140754334613612) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)) (node (node (lf 11068532857727317475340) (lf 138546787123216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192777) (lf 116561655005256) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1153035863212032012) (lf 141303419363561) (lf 141303419363561)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 95668450885678) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258007) (lf 8855247897879028072492) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 1130511268005314572) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1062950678941237304) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3154239499) (lf 954875284275494988) (lf 3154239499) (lf 3154239499)) (node (lf 175926223011896) (lf 9371864819434403758126) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 1098992666073038928) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 100059182333968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565)) (lf 3293529)) (node (node (lf 8707709976289488486540) (lf 14362001424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309182611) (lf 9371900864724097204300) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 1098979471933243412) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 112161125400592))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 16845766676) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 140751448440912) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801122323) (lf 1144026463994478659) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681115941660810297348) (lf 9372026949020989390894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 9076870070726705397868) (lf 3375405) (lf 3375405))) (node (node (lf 127005338427527) (lf 11543085072) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344237589254090412032012) (lf 954875276826345536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584177088541573222) (lf 7231952413996934955016) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3309923)) (node (node (lf 131403519221903) (lf 954862082686615592) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653364932) (lf 9371909876321398472788) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329415221) (lf 747687704002871332) (lf 68727329415221) (lf 68727329415221)) (lf 139648916504592))) (node (node (node (lf 22541129293831) (lf 12214362166) (lf 22541129293831) (lf 22541129293831)) (node (lf 417835) (lf 1144008871808598060) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 137998776188950) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9002893914660080746552) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 14362001475) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 1130537660848177232) (lf 128108541542600) (lf 128108541542600)) (lf 3408193)) (node (node (lf 10920724715757726105608) (lf 12080021520) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966988943) (lf 786496) (lf 14966988943) (lf 14966988943)) (node (lf 17114718439) (lf 8560226073697495678984) (lf 17114718439) (lf 17114718439)) (lf 3408241)) (node (node (lf 3691421747) (lf 1135017065582231592) (lf 3691421747) (lf 3691421747)) (node (lf 135254830145686) (lf 139652339056726) (lf 135254830145686) (lf 135254830145686)) (node (lf 1135041811574325428) (lf 936838888352776228) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 10939531304)))) (node (node (node (node (lf 1204359) (lf 94564442988588) (lf 1204359) (lf 1204359)) (node (lf 134702591025317) (lf 16107044904) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 137997836812296) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 1153022670817132582) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 42332338626565) (lf 963880282359513160) (lf 42332338626565) (lf 42332338626565)) (node (lf 12685058221) (lf 1144009971319963694) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 138001058758712) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 1044942872669519940) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 1135039058432458864) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 1144014369366474806) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 140753863925876) (lf 68726792429613) (lf 68726792429613)) (lf 3440973)) (node (node (lf 97318390292621) (lf 109957605818384) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226405969936) (lf 1135017065582428232) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363505) (lf 7674593210272011567118) (lf 141303419363505) (lf 141303419363505)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 954858784151683107) (lf 2483200005) (lf 2483200005)) (node (lf 11437512781245968695318) (lf 819749696624312364) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14832804045) (lf 1130533258238197772) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653533) (lf 107763951255620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95667109314694) (lf 112156629106755) (lf 95667109314694) (lf 95667109314694)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1130531062167699512) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 9076861048134287851600) (lf 3522847) (lf 3522847))) (node (node (lf 810742502000967812) (lf 6442778640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 1144014369366736950) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 6789149491433807593480) (lf 139104127393965) (lf 139104127393965)) (lf 3490139)) (node (node (lf 25841409253391) (lf 1144046255204073488) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 9371909871923351961676) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464106941382832) (lf 140753863868436) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 117653516083216))) (node (node (node (lf 4764852231) (lf 12080930868) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555800657) (lf 138002668584980) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106302) (lf 134152230699096) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182981059645083369476) (lf 1080980471888609364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 125908377215173) (lf 7896026217641687826484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 138002668585030) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 1035927981061849222) (lf 900815587817930768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 13690830912) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 9002839845076273135624) (lf 140203907735787) (lf 140203907735787)) (lf 3309929)) (node (node (lf 7010555477762724118670) (lf 954863182198259752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 9298239993616737894484) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 936845490522816548) (lf 139104664576213) (lf 139104664576213)) (lf 95668450738216))) (node (node (node (lf 79791760605864921497911300) (lf 109964249595968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548459) (lf 138550008840236) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1044936275599753272) (lf 3293443) (lf 3293443))) (node (node (lf 1515671) (lf 1144031964036055126) (lf 1515671) (lf 1515671)) (node (lf 48933166964805) (lf 116560312827956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960523) (lf 138004547862616) (lf 7449960523) (lf 7449960523)) (lf 3522881)) (node (node (lf 11745468587) (lf 918834384642424848) (lf 11745468587) (lf 11745468587)) (node (lf 130856783577290) (lf 16912449600) (lf 130856783577290) (lf 130856783577290)) (node (lf 9372026984762366017710) (lf 1098953083654438920) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211639)) (node (node (lf 12282388627) (lf 1080976068271767592) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 16912449632) (lf 53332287332425) (lf 53332287332425)) (node (lf 65428660084791) (lf 9002947946860493013028) (lf 65428660084791) (lf 65428660084791)) (lf 327715))))) (node (node (node (node (node (lf 155653) (lf 139648916504616) (lf 155653) (lf 155653)) (node (lf 64324987412501) (lf 1080980466318344232) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346960968) (lf 9372081028500401651824) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310421719) (lf 8707908128071660404772) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 109960357789828) (lf 10939531328) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 138000521805862) (lf 1925315) (lf 1925315)) (node (lf 3514795) (lf 1153049060304551992) (lf 3514795) (lf 3514795))) (node (node (lf 1810573) (lf 786467) (lf 1810573) (lf 1810573)) (node (lf 57730333745223) (lf 1135006070466150452) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 1130534363923857512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741)) (node (node (lf 8633859947400709554314) (lf 109955995140112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 918844281589432392) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 9076861008551869251592) (lf 62129722695761) (lf 62129722695761)) (lf 3219847))) (node (node (node (lf 1597579) (lf 11543273516) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574692) (lf 7895990184446622285868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 1153049059096592422) (lf 2089211) (lf 2089211))) (node (node (lf 13758472325) (lf 13423370312) (lf 13758472325) (lf 13758472325)) (node (lf 2072765) (lf 9371846805035894243374) (lf 2072765) (lf 2072765)) (node (lf 16443580645) (lf 16845766744) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 114355115524166) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 918834385984782390) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 96766150213640) (lf 132507057873069) (lf 132507057873069)) (lf 3391829)) (node (node (lf 130304007577765) (lf 13690830864) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422757064) (lf 139651399532616) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347153) (lf 140749300678670) (lf 141303419347153) (lf 141303419347153)) (lf 107213926793232))) (node (node (node (lf 13221568645) (lf 1080959579020197934) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 11543248940) (lf 101717107859607) (lf 101717107859607)) (node (lf 2072797) (lf 1130504671069667342) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 114361021104198) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1224988445433233416) (lf 13691543628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 140754334187576) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 140753058463832) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 819749693805658128) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 882802293115224072) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761)) (node (node (lf 97318524510375) (lf 11543085096) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762089264516544363790356) (lf 9298239989218691383372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 140749300744214) (lf 16443662547) (lf 16443662547)) (lf 1335312))) (node (node (node (lf 10134560903) (lf 100066497396790) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558569) (lf 963864884700430380) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457315920) (lf 138005084798996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304291885296) (lf 1108015262517346412) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5838659591) (lf 1135023662652096579) (lf 5838659591) (lf 5838659591)) (node (lf 7822338331541218279556) (lf 12080119860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960348811304) (lf 138005084799046) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424567)) (node (node (lf 31338833174537) (lf 1135002771930857488) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 14227767360) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 8560172030501967134728) (lf 132507192058031) (lf 132507192058031)) (lf 3211631)) (node (node (lf 8781505959233624260750) (lf 138546787123240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 1080981565830070358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664330421) (lf 7674674287159932289060) (lf 139104664330421) (lf 139104664330421)) (lf 112155286634531)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939257900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 117654187327528) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 137997836255240) (lf 778323) (lf 778323)) (node (lf 140204310323383) (lf 936845490657034278) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9597722763) (lf 1335360) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 900815587818078254) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1130517866820010022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 936856480001867844) (lf 3211529) (lf 3211529))) (node (node (lf 157236471185422) (lf 138549404860512) (lf 157236471185422) (lf 157236471185422)) (node (lf 57729796874309) (lf 138550545711156) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 1130534364192292972) (lf 68726792478765) (lf 68726792478765)) (lf 3227975)) (node (node (lf 59926403915789) (lf 6442975248) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 7896161336625625464904) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 828759097855115276) (lf 141303419363565) (lf 141303419363565)) (lf 3473789))) (node (node (node (lf 1089541) (lf 1144008874291871788) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 7527082324569524437036) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 1130494775330652172) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 936849889374634040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1140973579) (lf 954875276826345507) (lf 1140973579) (lf 1140973579)) (node (lf 139650796011694) (lf 8855355985369596788782) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906676933) (lf 138005085290612) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 17180590150) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 1144052852273938499) (lf 55528894341157) (lf 55528894341157)) (node (lf 127556839309448) (lf 116560447045686) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823949) (lf 6789140484234552836104) (lf 132507057823949) (lf 132507057823949)) (lf 3539287)) (node (node (lf 130303739076749) (lf 14227767312) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8855392030659290234956) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314353) (lf 11811880980) (lf 141303419314353) (lf 141303419314353)) (lf 100060054863888))) (node (node (node (lf 1105927) (lf 1135002774548742190) (lf 1105927) (lf 1105927)) (node (lf 105015642742935) (lf 900814489917128748) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604055) (lf 140754333843470) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 1044949474571255888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 1135019264605519939) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150469) (lf 1144009971320225838) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040927463) (lf 138001863344196) (lf 16040927463) (lf 16040927463)) (node (lf 3195179) (lf 140753998102616) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 954857684640038928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 13422362688) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574823) (lf 1044931879700856840) (lf 69826572574823) (lf 69826572574823)) (lf 3162467)) (node (node (lf 131403519221927) (lf 11677319208) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 9372081008709192351820) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 792724804888477732) (lf 16309182643) (lf 16309182643)) (lf 138549404860432))) (node (node (node (lf 11208417415) (lf 107214598307894) (lf 11208417415) (lf 11208417415)) (node (lf 12416630964) (lf 1080958476085887020) (lf 12416630964) (lf 12416630964)) (node (lf 876647) (lf 138000521674774) (lf 876647) (lf 876647)) (node (lf 17249059056) (lf 882806686732550200) (lf 17249059056) (lf 17249059056))) (node (node (lf 14429642899) (lf 117658683703382) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504451858498) (lf 7822338320538517733428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461640) (lf 1130531063778312272) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473723)) (node (node (lf 57728185999397) (lf 918833285130780688) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 14362001472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 1044909887320539144) (lf 17114718443) (lf 17114718443)) (lf 3309935)) (node (node (lf 16107577518) (lf 109957605818408) (lf 16107577518) (lf 16107577518)) (node (lf 122060220809366) (lf 131955757547606) (lf 122060220809366) (lf 122060220809366)) (node (lf 1135041812513849524) (lf 7674728330355460833316) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 117653515862051)))) (node (node (node (node (lf 1335429) (lf 963864889196724268) (lf 1335429) (lf 1335429)) (node (lf 134702591025331) (lf 786472) (lf 134702591025331) (lf 134702591025331)) (node (lf 12765696389844770111562) (lf 1130511267736879112) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1144050111280365750) (lf 140749300875302) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 13624270987) (lf 139648916504640) (lf 13624270987) (lf 13624270987)) (node (lf 4094074925) (lf 1080959575597252654) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 936856480538820676) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 139651063988320) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 954863182198341686) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 1130537662861443182) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 11068532865973856059404) (lf 139646432968720) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750363153) (lf 9298113886230101524552) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074449) (lf 9003074034455920082956) (lf 132507192074449) (lf 132507192074449)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 918829986595848227) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 137998105100300) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 1071957878195994680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9961448974183116652550) (lf 963882481382768716) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 21475369020) (lf 954858784957300782) (lf 21475369020) (lf 21475369020)) (node (lf 15369543845) (lf 138001057890360) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 140751447720016) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044026257412) (lf 109955994943504) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167996939) (lf 1080963973644025910) (lf 5167996939) (lf 5167996939)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309)) (lf 3342681)) (node (node (lf 8707709974640019669132) (lf 786448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 963882476886474828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014896) (lf 140751447654420) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 112155286855696))) (node (node (node (lf 4764803079) (lf 98966985769012) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 7896125292435443646508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 138001057775636) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 127555160834136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1243022085866012676) (lf 1144026468625399884) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 117111747322053) (lf 138550143057966) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 9076897092324469669996) (lf 3391789) (lf 3391789))) (node (node (lf 819750800901554310) (lf 1135001672419213328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827885064449117683724) (lf 963882476215304256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 828737102924939272) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342691)) (node (node (lf 96218744414351) (lf 98962489376808) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184283844) (lf 1080980466318442580) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727329300533) (lf 8560036937906308562980) (lf 68727329300533) (lf 68727329300533)) (lf 139646432993296))) (node (node (node (lf 22541129293829) (lf 13087719478) (lf 22541129293829) (lf 22541129293829)) (node (lf 1414197357230571562) (lf 131952938975276) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1990885) (lf 137998776336406) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1153029269094957112) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736550504384708614) (lf 9298077846437966217268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582792) (lf 1130538760359821392) (lf 131957033582792) (lf 131957033582792)) (lf 3440961)) (node (node (lf 1400875) (lf 1135006070465789968) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 138546787385408) (lf 16040730767) (lf 16040730767)) (node (lf 140203773452463) (lf 9002947931467330224136) (lf 140203773452463) (lf 140203773452463)) (lf 3457393)) (node (node (lf 12282405043) (lf 1144024264971190312) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 16107044960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8560226089090658467876) (lf 2023543) (lf 2023543)) (lf 13087014952)))) (node (node (node (node (lf 1335431) (lf 107213927219244) (lf 1335431) (lf 1335431)) (node (lf 846777897163571364) (lf 16912449576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2056413) (lf 1130531058946473992) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 936839987327451174) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 42334217707533) (lf 963880277192015939) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548469) (lf 7527172397661583638574) (lf 1548469) (lf 1548469)) (node (lf 7315693605) (lf 138001864065092) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 140750642413636) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 1135039055815114819) (lf 1351843) (lf 1351843)) (node (lf 57730333745161) (lf 900819987475267638) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 140754334679156) (lf 68726792233005) (lf 68726792233005)) (lf 3457357)) (node (node (lf 95119232770189) (lf 1080973869248479248) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 1144024264971386952) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 1153012773601722382) (lf 132507191877809) (lf 132507191877809)) (lf 3539327))) (node (node (node (lf 4630683653) (lf 954858784151855150) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 1130537656284774412) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 936856486444400708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9346855575561) (lf 112163273048140) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 9371900848231422787630) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130533261190987832) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 1153051260938453072) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682631049378) (lf 131948911853584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 131953610063926) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 747672310840082440) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539291)) (node (node (lf 61026049810471) (lf 16912449552) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 1080976068271931468) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 7674584207470803320854) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 10939531280))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (node (lf 9076653868811560468630) (lf 8855392013067104190508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 16845045780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 135251742343256) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1243039680132456452) (lf 14228414548) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 117111478853765) (lf 819754094670823476) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 16845045830) (lf 62129453998121) (lf 62129453998121)) (lf 3457327)) (node (node (lf 8486322024707295297670) (lf 918829986595848208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1135019264605519936) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194347) (lf 1153022668803866632) (lf 16175194347) (lf 16175194347)) (lf 3342697)) (node (node (lf 8781505959783715651750) (lf 100062001020968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 9372026969911710318676) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 96768029818916) (lf 139104664576181) (lf 139104664576181)) (lf 100066497314856))) (node (node (node (lf 9740205152082650513412) (lf 112161125400640) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056381) (lf 139649520484396) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1098979471933505592) (lf 3326211) (lf 3326211))) (node (node (lf 12416376969) (lf 131948912312355) (lf 12416376969) (lf 12416376969)) (node (lf 57729259987013) (lf 8855401024664405458996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 138004682096728) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 11611234443) (lf 954863182198259728) (lf 11611234443) (lf 11611234443)) (node (lf 122059750981774) (lf 17046683712) (lf 122059750981774) (lf 122059750981774)) (node (lf 1974385) (lf 140746615881736) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 16308953267) (lf 13690830888) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565960) (lf 17046683744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975162455) (lf 9076734923155465437220) (lf 69826975162455) (lf 69826975162455)) (lf 548904))))) (node (node (node (node (node (lf 155655) (lf 139651063988264) (lf 155655) (lf 155655)) (node (lf 31339638464533) (lf 14227767336) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 139654889193596) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 1153049058962374692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1138699) (lf 6442999872) (lf 1138699) (lf 1138699)) (node (lf 2056371) (lf 7379517380278345973806) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 1130504672680280102) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 9076861034940148318264) (lf 3547567) (lf 3547567))) (node (node (lf 1810621) (lf 1335392) (lf 1810621) (lf 1810621)) (node (lf 48933166964745) (lf 1144013269855109172) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 1417261) (lf 112155286831120) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8855355999663247949896) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 1153055654153191432) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375485))) (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (node (lf 1098981675520925860) (lf 783720899605282860) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 9076861025044543668262) (lf 2056435) (lf 2056435))) (node (node (lf 13758734477) (lf 1135017068199903304) (lf 13758734477) (lf 13758734477)) (node (lf 12819292335) (lf 7822338317239982850094) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 138004279984232) (lf 15638241477) (lf 15638241477)) (node (lf 3227925) (lf 1044949469739221062) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 17046683715) (lf 29140078370853) (lf 29140078370853)) (node (lf 127557309112516) (lf 112162400469046) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104127639757) (lf 1153003977105915912) (lf 139104127639757) (lf 139104127639757)) (lf 3424597)) (node (node (lf 103915728511117) (lf 1135019264605519888) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 9372081006510169096264) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 9076861011850404134926) (lf 141303419347121) (lf 141303419347121)) (lf 95660598910992))) (node (node (node (lf 11074117765) (lf 11677319203) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 1135001672419377196) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338135) (lf 1130511268139532302) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 11811881030) (lf 2089087) (lf 2089087))) (node (node (lf 1225023080250851340) (lf 13690830915) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 46734412161093) (lf 1080959575597514798) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 107760394485828) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1108015258624950360) (lf 3309863) (lf 3309863))) (node (node (lf 30239724216359) (lf 94562295316496) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 918844280247222336) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007367613317292) (lf 96766150623240) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490145)) (node (node (lf 97318524510351) (lf 1135001672419213352) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 9372026965513663807564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 140747555405846) (lf 16443662515) (lf 16443662515)) (lf 548880))) (node (node (node (lf 11208302727) (lf 918834390481076278) (lf 11208302727) (lf 11208302727)) (node (lf 35737953542185) (lf 8855401020266358947884) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401323098192) (lf 138005219033108) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291885296) (lf 140753327489132) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5838921751) (lf 1135023667417153620) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1144013269854847028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960214593576) (lf 138005219033158) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178809)) (node (node (lf 57728185999399) (lf 1144009971319816208) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 1135023662652096576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734831) (lf 1153029265873731592) (lf 17114734831) (lf 17114734831)) (lf 3244399)) (node (node (lf 132503030849709) (lf 918844280247222312) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 14362083414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 8560118002699601379364) (lf 134705544077493) (lf 134705544077493)) (lf 112163272884264)))) (node (node (node (node (lf 1106053) (lf 900827139401121836) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 14362001448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 1130494775062216712) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 96768164036646) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11476770955) (lf 548928) (lf 11476770955) (lf 11476770955)) (node (lf 4362575925) (lf 954858784151830574) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 107758045675588) (lf 3293449) (lf 3293449))) (node (node (lf 19193905174) (lf 138546787385411) (lf 19193905174) (lf 19193905174)) (node (lf 44535120437257) (lf 139650057355316) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 1130537662727225452) (lf 68727060930661) (lf 68727060930661)) (lf 3260743)) (node (node (lf 11068316684945203691532) (lf 131948912050192) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750395921) (lf 954873078608461896) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 936845488912203788) (lf 132507192107217) (lf 132507192107217)) (lf 3506557))) (node (node (node (lf 872488965) (lf 1144021519279570988) (lf 872488965) (lf 872488965)) (node (lf 65424767508503) (lf 7822230229749414133804) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 138000521592844) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347516) (lf 101166881636408) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1140973575) (lf 954875282128011340) (lf 1140973575) (lf 1140973575)) (node (lf 175926223011896) (lf 112161863598126) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 138005219508342) (lf 15906676901) (lf 15906676901)) (node (lf 3326231) (lf 140753058463814) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127557309112456) (lf 9298113876334496874550) (lf 127557309112456) (lf 127557309112456)) (node (lf 132507057823917) (lf 7674584199774221926408) (lf 132507057823917) (lf 132507057823917)) (lf 3211609)) (node (node (lf 8707709976289488486564) (lf 1135023662652096528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 116561923440716) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 134152230699028) (lf 132506789224625) (lf 132506789224625)) (lf 4295254032))) (node (node (node (lf 1006706695) (lf 1135002771931029550) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322663) (lf 109962706092076) (lf 135802505322663) (lf 135802505322663)) (node (lf 778327) (lf 137998775795732) (lf 778327) (lf 778327)) (node (lf 141304358953199) (lf 1098992670099800144) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161207443) (lf 1135019269370642508) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1130531062973005892) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 9076861061328427384936) (lf 3244331) (lf 3244331))) (node (node (lf 100617059360903) (lf 94564442800144) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 1135017065582231616) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826572574767) (lf 1098975075229401096) (lf 69826572574767) (lf 69826572574767)) (lf 3195235)) (node (node (lf 105015240155279) (lf 1135002771930857512) (lf 105015240155279) (lf 105015240155279)) (node (lf 120960574963908) (lf 117661971955796) (lf 120960574963908) (lf 120960574963908)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138546787147792))) (node (node (node (lf 747680011046158471) (lf 12214255651) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 499755) (lf 11543511084) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1130504671606538262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249042672) (lf 882806687940509752) (lf 17249042672) (lf 17249042672))) (node (node (lf 12282159239) (lf 1080981565829988387) (lf 12282159239) (lf 12282159239)) (node (lf 12027664485213765386246) (lf 7896125296833490157620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131957033582820) (lf 1130533262801600592) (lf 131957033582820) (lf 131957033582820)) (lf 3350935)) (node (node (lf 57727112224777) (lf 98962489376784) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415695) (lf 1144031961552699456) (lf 14027415695) (lf 14027415695)) (node (lf 140203773485231) (lf 140746615734280) (lf 140203773485231) (lf 140203773485231)) (lf 3342703)) (node (node (lf 16107577516) (lf 1080973869248479272) (lf 16107577516) (lf 16107577516)) (node (lf 1108007568553951382) (lf 9372026971011221946454) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1103514964915290292) (lf 882795692824231972) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 117658683621416)))) (node (node (node (node (lf 1597573) (lf 963864884029186092) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 138546787385384) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 137997836664840) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 8560118003799113007142) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 909820592747806859) (lf 139651063988288) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8389107765) (lf 11677466670) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 140754334040102) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 16107044931) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 100062001102902) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 1130538762373087342) (lf 62129722466349) (lf 62129722466349)) (lf 3293515)) (node (node (lf 11068532865973856010252) (lf 918844280247222288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62127843385361) (lf 117661166649416) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 9076861010750892507148) (lf 132507192074417) (lf 132507192074417)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 918829992434565166) (lf 1409392645) (lf 1409392645)) (node (lf 11437233557518980268054) (lf 9297969755648862617644) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8389369941) (lf 1130517865075179532) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 1098979475960266808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745222795) (lf 963882476215304259) (lf 11745222795) (lf 11745222795)) (node (lf 21475369016) (lf 8855392014166615818286) (lf 21475369016) (lf 21475369016)) (node (lf 1892455) (lf 1130517868027969592) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 9003056057440805912656) (lf 3473695) (lf 3473695))) (node (node (lf 99517413499013) (lf 112155286634512) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328511995280900106) (lf 12214599734) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127590605) (lf 1153011673687425032) (lf 139104127590605) (lf 139104127590605)) (lf 3359067)) (node (node (lf 8707709976289488437388) (lf 16107044880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 8855401037858544992332) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 1108015258624950292) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 112163272884240))) (node (node (node (lf 1543626759) (lf 918833290969448500) (lf 1543626759) (lf 1543626759)) (node (lf 9076653869361651925142) (lf 918828888426643500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2089183) (lf 138001863180308) (lf 2089183) (lf 2089183)) (node (lf 140204310388927) (lf 129754184122456) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1243039678052057092) (lf 963886874261880899) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125907840344261) (lf 139649654702126) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1153055660864077932) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981531652258) (lf 1144008871808172048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114947084) (lf 112156629106752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584177088541573166) (lf 8560117987306438590472) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3178857)) (node (node (lf 131403384971431) (lf 12080021544) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 14227865684) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1153012775078117412) (lf 68727329169461) (lf 68727329169461)) (lf 139651063988240))) (node (node (node (lf 40134926016521) (lf 1135007172595253302) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564861) (lf 9298239971626505338924) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1130531059885998102) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1044936275599605816) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 1135024764781297750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 140754334384208) (lf 131957033566408) (lf 131957033566408)) (lf 3473729)) (node (node (lf 3154485291) (lf 1144013269854748688) (lf 3154485291) (lf 3154485291)) (node (lf 16040681615) (lf 16107044928) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 1153035862943596552) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 12148170899) (lf 954875276826345512) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1135039055815114848) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 8707800041680603316260) (lf 69826975260759) (lf 69826975260759)) (lf 131952334995496)))) (node (node (node (node (lf 1597575) (lf 1080958476085461027) (lf 1597575) (lf 1597575)) (node (lf 9002857885867424759972) (lf 17046683688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1153035864956862502) (lf 1024123) (lf 1024123))) (node (node (lf 11610988683) (lf 109964249792584) (lf 11610988683) (lf 11610988683)) (node (lf 16980091061) (lf 7896107279136445759534) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 16845766726) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 1153049061109858372) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 109963377180726) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016382146554406048989228) (lf 140754334695542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539277)) (node (node (lf 130303739125901) (lf 13422362640) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948557) (lf 131954818023496) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347177) (lf 828759097989333006) (lf 141303419347177) (lf 141303419347177)) (lf 131952334995523))) (node (node (node (lf 4630814725) (lf 963865983540641827) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669491) (lf 9297978762848117375020) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810645) (lf 140754333827084) (lf 1810645) (lf 1810645)) (node (lf 9445872513900345131196) (lf 107763951403076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 44531361898509) (lf 1080976068271767587) (lf 44531361898509) (lf 44531361898509)) (node (lf 680003) (lf 963865984212058158) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 1153055658985029712) (lf 3260709) (lf 3260709))) (node (node (lf 1026915284114751620) (lf 327696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1925323) (lf 9372026953419035902006) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 8560036922513145774088) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163)) (node (node (lf 61026049777679) (lf 17046683664) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 13690994764) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 936845489583292438) (lf 1990771) (lf 1990771)) (lf 6442999824))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (node (lf 1515577) (lf 116559775957036) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 138004279394324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 17181311064) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040712) (lf 138004279394374) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506479)) (node (node (lf 31338833174565) (lf 954858784151683088) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 1144026463994478656) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 882780298453483528) (lf 132507192090799) (lf 132507192090799)) (lf 3195245)) (node (node (lf 8781442908838841073806) (lf 12214255656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 138552693194836) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 1044931881579905060) (lf 134706483601589) (lf 134706483601589)) (lf 10939269160))) (node (node (node (lf 9740205152083120300038) (lf 116553870237760) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1564851) (lf 9372080991117006307372) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 140749837107256) (lf 3350935) (lf 3350935))) (node (node (lf 1515657) (lf 131952334995552) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 9371909858729212428340) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 138005084799064) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 15772000427) (lf 12214255632) (lf 15772000427) (lf 15772000427)) (node (lf 130855844003982) (lf 1144052852273938496) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129856946281) (lf 8707908112678497615880) (lf 62129856946281) (lf 62129856946281)) (lf 3342711)) (node (node (lf 8929043885775664726162) (lf 1135019264605519912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438565960) (lf 1144052852273938528) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975162423) (lf 1153035864822644772) (lf 69826975162423) (lf 69826975162423)) (lf 1597480))))))
set_option maxRecDepth 524288 in
private def p28822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c31b85e8a037167c6ff501981d203346d44f839f061c0280bc0351fcd4056260855480ff01fc6fa501389a216b42775011822e132c0a5500f89a23d32806c4d11e8d0bbe1eb861880ff37c41778dd100aa01fc805c6910dde1c4c7ca500989f237e2177cdf100aa37cc03f86910dde1c4c8028dfd09a2047c1778dbd04a2056a802c2bb098e0f6417942ef85760f6c1774ff9839a075270ec04d200a34bc03280671be236f46e88e1d1ff20c146f94ff99ff237cc15d83db1fe20bca802cdf7200a05a403b8ddb1ba240246f884bd057601b46de804d1be60f6c17987110e7e1d6c26f50098afa15fc0f681cd1bf140168029007863a37ca3aec6910dde1d7427150059fd237c425e804d20073f9403e50018f061a2c03e4fff834e066c1454ffd857237cc6d483db077a0bcc1698ffb9e321c2a7fcc16701fe37927fbc73f0d8d3e9e2108366868b3e9c37f42d1835202a41a283651bda00d41684ff5801e00642488df7092a06a46f6836501513fce24884e29fe33fac2714fef89c63fb67c98feb9ee61d5a7f4c0311b513f9e15c849f07760b4a7f2c6911fc71bbc3898f9287e70aec17743f187e2107c1f94fe187520fba7efc5c3096212327eec3bd05a53f667eb8fd901d13f6e01a807c9fb3089c3874fd7898e0f84179468f9f6601543ad807d04b71cfc347425984b209fc12d4fd580821e027e9c4a509e53db608a8f6c9fa317a40fc85469f9f1df434b4fcd822e05940a48f8700f93f2e25f805d02953f262e186189f8f045c066822b029603a47e2c6c5044f1dac3564223844e09e41114fc38c4211243248fc19dca043a7dfc45307d53ef622b85670cb13c7e1558f1e946f0a4c1478291146d3eee20e8417055219727dcc11d008e04ea2f9c44b1ec917b619c837c8a8f17cc23a85ec8a87151c23985429f6f187c21c809d1ebe14740ca8fb58f1a1b5e3bb86d6812b0e0c1bd809501753ece25e84e29f6312d40a14faf8b8617aa7d6c5c3096217aa7d5c2a704a53ea6377875c9f4f1e0c3848f929c3b12f425f8e1c8f33023405d4781811a02a230dc6250c4619a230bc61708fa186a0aec11f09ae057211dc23b0f321b963c086e49f4b10fc1e84fa38c2a184c12883ec9f4309241f64f9f8756173a3bcc70b0f0a1de27cec64f0af53e6e7c98f7d00fd3dfe02a8f7e9f3308b40a54f97803a12327cac4cb1f270aec1784f9183a2194e329857a9f1f074c0f64f8d857601841794f8b83ea0a2a7c4c11f09aa12327c3cef10d153e160318f6a9f071e143464f819de21d5a7bfc2bb05e201ec7bec7090f061a2a393c7810e4d3bb630f8eec9ef715e405d837c9ef313342774f7785720b427bac2bb05d93dce3c1870893b308b44ec462f8c3e18ba316c61f0c593dbe3138f6e9ee30ae424a830d05a13dbe2e2842a9edb081c24b803b02651b9e24a831109c51b0e08b805d04560524134c2690d861e0c3734f6b82f6024c05d4f698bca19027b3c38f018d3d9620584609ec7189422a860f0cb93d862f085db09193d7e14c851d0c653d761498433088e1ad6231840b856a0d663a387490df10d561aa840b06b11a0621c85131dd90f9e1f386810d69190e22086429eb70cfc31484570ada197c14085049eb3188c32086430b8612ac2464f57823a010c259821b02813d563468677801a19dc33a4f5388c6192c7a8cee30e813d3e15586608263125c0984f4d823e09140ad4f358552196a1e5c07102010f261e483cb0855075608f84d102b1002604981d50175000600480011e693d2e0fe828a9e930a4c15a4f3983960562398c6771e7119e633c873108013d1e08f815a8cc318943304f4583963c327a0c2c11e813d0e1d4842a9e830bac1ce82e89e7f10ec21546bd800e000435e4f3d8f0a1a923b1c7830ec53cee25a804b05cd3ce635280d49e6f16bc0f64f0d823e0552360c44508551af606d8f0d080119fe3c286bc839319fc36041c5839207141454f35892a138c78582d29e671dac3984f318012000478882d29e5310ac13e81088d633ca43584f2f8a920782344c6b10d121d042314f2d89ae056a795c11f02b93ca63ca87409e4f120c2f54f2582f60782791c43b079d3c8678a84629e3f189422b85790cbd0f5621f83d48d531dac35447618efa1d8278ec5c30bd13c3e78783fe9e1b3c343524f1b8c46190a78cc7850e013c5e3b0877d0e051ca63ca87288dab1e2c36a4f158f121d0a395c66316f51a06340872a9e2711041b64f1188023c3e3808f0d8f0a1cba32dc6250cb53c2e38087850eb13c2627f853e8ee31dc42c3479382f6077227bc4710c2913d627a847109ed1dd626986148ee31e4c3ca87708d071a0c3ba425d84ba3c1e14281e49e0b0484091828a9e0705ec0d94f018c460a8c29d86449dff1a0c34e80c68d3f3bcc15846858df2031c342869e94a30a4c1488a509dfb1bcc370c78b0dc13bee16182c508551dce3b985889df314540ca4ef783ea3bd60bd829b05153bce3c486f29de31e0c361479d8132031a3a6c79d0df70ac4343c6870df519ce339874d08dd1b763bb86dc8db31e5436c4eef87520f42776c5870c661dce3b987898f161e22775c2b502223ba63788ee78f2a1ac2772c79b0d731d2435c4ee38f2a1e4a770c29b035d3b7e15a8edd8f261e5437844678896043a232c467080e119276dc33f06f5) (ReplayFast.packedGroup 6 0x5c46f28ddb02aa01ac1688dfd048e135c812815685a3000c697900102d237440358d99001e0c2415d8fd707c21c2c7ec8785017a1c041688d8a82ab34bc06680031be20c2415d900102d2374408f81711bca376c8038dfd1fae0f84387876b0d5a03a4114815502b5401e08f900aa00334bc0019007200140ae1e190218e861c963c587249fbb0ae424a8fdca01b0aec80643b59ede10ac06783b4a00334bc6f8805520424002169c2b905a5409e08b814aa04b07341bf415582aa13540e5837e9feb193c3094e1d817a01ea168cddb1a5e000c00c8ff505a2387280ec4ab2039408634886ef0e26000c80dc4bd1f254066018807ca02702dc015500d87b60bca7f6c4bd1fd9402e26b90209f531a447d484e09ea715e47a74df59f0601f26f6c4f90e9f155423787650f0a1d3a3bfc05d1f8d1dee21d83d08ecf11247a9400b8982002a3afc59709e11ba610586a48d5f1e143af4383867210aa1bfc37f08420e0a352c165045a09a42644693816a1e0c34942ef8efa1d9a001c00305ee0bbc6fa46038f2a1ba413a400b89f2180c3bd877f0f0a1bbc3a786af08de002c0744003800637b407f86a49fd3033406dc3bd007a036a352cdf50d4a000a6fcc29b044937de2e186128d4b37b407d8df71ba237b40268dbd1a5e37c426582bb1be60f6c179870f0ed61ab438587850d4a36a401880cd01d208a4136820101a937de026806d00d636642688df1206615f47f48ddb0b2e168c6fc8df7098601fc27c87110e7e02c481d4fe99b7a34bc6f983db1b523f660188fd89bdb37c46f680671ba2132c6f280651b7a08ac15d804d1fd13f667ec80789ffb11a47c94fd98d221bbc38983f29bdb34bc6f8804d020201b46e88de502ca402a39ac0311fc511ae1f0822f1fb1100611590108007000c6978df501fe03e46f28df1080236f42358df307b6017c19187351bd911ae114822b20191006235805f010a00540228ded1b523ff46f98dd107b613440ad8229080140368068dd08e1301843844fff882e0faa39acda9080303341de80e908021abc37787349ffb379411584cb00be0aec7f4cdf307b60bcc387876b0d5a4062174c2c105d13d3626784ee9bf7109421083ea8e630a140ed472f8e021e14030902488d703e46de40738646404a001cdf500e6000a178c2c1009240ba039c72f05e237440b28de51be201546f980731bfa40141ec80fb0e1e36a46de876b019a08d435680e880e7376c02a8073091e11ac23484cf205613bc6fb84991bf6170c07d8dbd07b60bcc388870f0e7e1dac3b686ad01f636f426790271b521854066822901d10bc66f88ddb00aa0bc2397cdf11fd20154039846920051c268028dff099119d619c83808993045c26445bf8e020ef43c282438e5e101203ac4f90a3d01ce2df8d8b1bb61c2481c8dd102ca379408b807500e637c426586750452090c0dc814d0d921bbc38990308ceb0aec136820101f637cc6d48dbd07b6033417987310e15090e7a681ec847f08fc1218ffe8b7f1c2480d807500e637c46e884cb0576376c0b28de5022e03ec6f98da91b7a03341ed8ffd05e637b438587110e1e129c02487850e7e1dac3a787010cea1db4356800d01d2021c114823505a237f46fb84cf0b7e13bc8138614a06b0334074501b8e1201cc6ed82f19ff237e4268811f02b206e40388df120360bc426190351bed40ee3b685548e131c246f85039817a376c6cc903783960752384cfe90e1140c602a8f949fef0aec11a8fd7202237fe7fb87108e1337fc6fe80550e1240c281ac71109f21cfc3b685550afa40ce27784f5094e0ca2818c4c71f2540be1b282e6a053014403e4dff9bfe37c21b1c36306b610aa6ffcdff1ba2014c805d00b00a64002804c453085540067f4807c9fc73e54384d0010e1137fe6f8811f099e01540ad822904a236f47f1807d000a37cc1ed80e90d5a1dac3878dfe9fc7015434886ef0e2637fe6ed82f19ff237e403fc4c31f25000e6fa800300fe37fc6e882f11be11a5e7f186c885e337f40298df3200a1c243c1868b00a640a203fc07f1bfe37446ed81651bca014c2358469099e40ac6fb84991bf637cc6f882f11f920f5c34b82f29bff13446ff8df29f370154802424f8b8e0a2a125c24b049e0a2a03fcdf100aa11a47cd40039bea01fc001902b1bfa40246f8502d8f0a1d3c237501b8946406a815c4a3099e406a809c4a709e537fe08f81591bb6072c6cc804f1bfe129c2528ded1bf600d47f38f8300f137fe8098dfe85df13d47a68dda800737c40018de505de133c6fe900980aa37cc80286978e121e0c345902885df37dc6f98ddb00aa402434b8dd109960bc408b805505de40a67f48078a04f191c2be85971bf213e42a942ef85761a3434887850dde1d3c38985bf05de0bca178c22900aa0bc46de8249201337f480287090f061a2c03c80351bda129c80442f180aa0aec1ed82f105e540963858f94a01313bc7a6c5ad1bfd16fe23a85bf09de11bc2cb90088d2f015415d811f09a23d340ad8dbd0452091c6fe8fd707c20bc6384870f0f061dac34586ad00f2001407440039be2015415d81651ba2376c08f84d102b23fe40e581b91bf2366426182f10e121c343c1877d0d161a5c05a800300f13e6608b8053099313247cc502389fe1502810c24702b5407e15c803505a5406e80d84eea03b)) (q (ReplayFast.packedGroup 6 0x41040b38d971c4e06dc0e584711e1a04fc0a08eb103ea06840cc828b049a37240f6805f07423e4c7fb8eba859f010c7f482f71e760c942548e271d8e3ac475d813f0996068c6cb834b1b6e0b3c82386fe9fd3021c03180850086382407f8e870fdb05b40af8ecf1e76389a043c0631d8e36dc0438ecf0efe3a8401e87ed0086382425080ff1d0e081c09986bf0d523fa482247ed80c6021417b8ffa8eff01141918084810f03e48208ec71b6e05547508063008a021475882bb05ee3e3c6cb80371b920fc4066872300be0f6c3bf870b0fda389c33b81cb010e02ea7fdcffb1d9e3cec7138eb11d8e1dfe26580ff01f23a1c6e4877f1b6d3fee7fd8ec6a08312dc25f81b71c4d3fee75884bd20853e3e82590491d764104046804100c6021417b8f8f1c12125c75884bd09c21d5c7fd8e27209b072c05d4f8f80c6010404282f72096412475d808d034602a409f847105ae06dc7508f8f1c4d412e824808d0082018c82580851c12068c054813f05ae110c8075049811a01040319049010a412c70481a3073a02a2825c16d207d41260318041010a0dd476984b905ee0c847588ea11d8e410e82190479ee61c8c822c0f91b91410e24a87571f65410673280630b063b4c0e987989f1f12fc8208f8f1ed141063ac8f191d8e1bf46db4f8f8afa160c7698f8f1cc940fe07f8e86829312fc0b48148a01b014c0b49018859f00f41674fb793661e0e4da83f7135907660ec87829f473e8c6f843b38766172c068472380be40321cdc03906960e6a390c4610dd61d0a1cdc39b0e461c8478c8f731f6d40f60fa821c9f3f07f47cf503b8306123281cc41f084a0e023c2c0670f0a0dfa7f7c4bd092a3fba81bc503011e0612819c0eb005540c678584de9ee30d247b8502f8b2e3de2167c3bd059d40961ed9034a02312947a6500f86720d9a805c2a9051540062cd81ec9fff12442c284de88073ccc20145bf8b7e1bf27fec2b9019a0ef400686ff059d11ae2e1846a9ff73dcc7ca4ff79ff637c601c8df09feb127c1694ff1899e13ca3bfc3db0efd3f7e02080849fbb133c6fb478b8f1637627ecc3cf084a0da21a2c4bd0689139e033878489cb139c23484e49faf12b43564fcd972e039c58f425d854e09727dbcffd1eed3e8e7858f689f233da424a803d0eb23c641694f69892a13827afcf951df337fc7e54df186963dc2364c6c91f2937962e7848c8f2b107c212837c8d931c4c36481488f17377c0b38dcc8f0b07343c1c4d502b11df620b841b06f90ed677d83b48eef135c7d1475f80a63f32347c3090d1d1a0630f8680899312fc26446a580a61a923aac2991f6d1d4e14c8ef88ea30b046f84749899a1d7a374c0530dd11d1e1608fde8e7f01847fb440180c2100239ec59b1f2104c608a81308e77187c7af47398c463da231ac61f0c6904d608a8134825f04540974133822a04ca167c2b9059d053608b814c85e70aec1794149822e0522326c6210c99192631086488c63187c31842f585760bd2319c61f0c65192e310864a8dfb0c446f246bb8dfa1aea350c6fd0d411bb63a486ec8ddf1d243a346718dde19c233ec6ef0cf91a6637786988d231bbc34846d18e7e1b4233dc73f0cf51cce39f87328e231cfc388471d8eee1c72365c7770d951a763bb869c8dd71e2c37546cf8f161b3a38cc78b0e311c563ca87148dc71e5437141798efa05e219bc785066d1b363c286cc801b1e0c006446f8eaa11ba39bc75308dd1c5e3a8846e882b1cf420a47158e6e1052376c73b08291bae39c8414866f1c5419b46d18e2e0cda13ac6ed04e91b3e375827482f31b3c0bc46cd8d9a05e2338c6d102f10036338800c8cf719ec006467d8cfa003203fc05b00fd3f2e03090109f370c1c7cd4fb1823a3ec27cfc6271f3d3ef63128fbc9f2b01847ca46438c46190a7b6c16d1ed9002603580088b9f189c2e741858242061232cc6250cb11976312865c8cbf189432f4159823e05620abc11f02ad050e08e8142828304740a0413d823a04f209fc11d027d0b9616082e485d70b0417545058c521412320c6230c8118fe311863e8c7b188c31e41ff824607fa09dc11d02751916311864485cf0b0417342e385820b8a128c06d04a13d4e22b8f529ec701b48074f3b80d640da79cc2a91ec53cb61608f3a9e0311047804df186be0b9a6edc02b08fe0562176c4bd05763fc41764dbd87520faa0aac3111e59000e0aa80f90005052e25f81171bb6052a001cdbd0006017c6f841b780ce047c79c41b1836209ec0db4fc788360e027e2c06701093e062b585b69def15fc26f4dfd80ba045c81a8fc51f9537ce1888fdc9bcb00f47ee42f1895a0bc26e8c2a71ded36a603390068d931bbc364476b88323ffa356c33906d511ae2698ff482b713fc76d4003800603fc0aa40039b52000c6f884bd1bca37cc0ad8dd102ce3f1c7c0415b9be2000c6f28df3060a36a425e82bb02aa047c0338fc71b7a03341ed846b05e637f438784d70ed61ab481a822902b53f1e07c81549f0336f41ed8fc69e5b00f43738f0b1fb913260b384c91bb73e042714251823e0944796446b857611aa697c42507e90556697815500aa37c26ccc45307dd05560018d2f200205c46f280fb02a9362e08f824709ae055a0aacdbd02aa36a2380c11f02b60564168c23d038905560018d2f1be240040b48dd1023e) (ReplayFast.packedGroup 6 0x1646c281d91c4e058434b8e0883b301ac0ec469780f201646c281690d2e3b3a6d3c4bf0dcd365e24185ee9a23011c09f468d8de20ad2097c207025d02266db80591b0a1a3474380891c4e05946cb468d80b236146db80310112389c6d3804f1a223b3c0b484bf1cca3b1c18e900d0d1a1a2c12d8f191de21d6c6f981491d4206e46e48f4509c1372624784970926382476a804b0ea11c0625a87009a23022471380591b0a344470481611b2f00c46d3804f1b2e414403e4d97a0a21a2c7b980891c4e3e547584d1180f21a5e254902f1cc9140e2e381fe87e70124172408981123992120c4b500960baa11ec75b09c9066625e83090066125c34b408980f2135402c8d851a220734044815902ae006400783f30b2e3b3c0b8816f1d0e3824120823d209e0a2c0cc850303090fce03c81cd09aa055c1f984730af6115c15490010cb90fce03c81cd09aa0564007815700b2361468883f31d9e05c40b78e871c12090411e904a87e73de403c408980f213546d38e1d1d9e3fe42cb806d1d6237240448d970d163dcc75880591b0a369c0278fe907e5022602c8d8505ee0bfc04484f09c3b369c02c8d851e6e414c6cbc0591b0a013c70e8d971f523824019807c9f5301646c281a3008e04fc25a8fdb1d413cde02c8d851b4e013c79b4f7f890611cc2f74f3780b236143458f731d620c2480d4e1d805e013c70e4ed380b236143afc0551d611d4610d81408e03012c17446979f5201ea0d0cf0b1eed01e60d08ecf00b236148298eb100b2361403c8693806236da03cc1a11d9e01646c280551da612e403c41a18342399203cc079200519f6253831f0ab301243a84557894a13b2236c55708da1562261c4a11eed06ae17f8f928343414402c8d850342365c01781ab00f23b4c75884c320050756261802f01863dfa0d3c33b0a09068602c8d85034200b401990471c1106860d5807900b236140d08e27034e1a2c0ea807c834f3b4c26281ab1ee63ac40d38f92834306ac03c8ed300b2361479d8da703aa068403e41d5834e3ac20d5c0591b0a014c0278e271e76369a0d3c0591b0a19f417f80491d4106863458f7300fe3ac209ac1b90ebd02262538ea080f33b4c02c8d851a2204d4007802d204e3b3c82880891b2e01240238ea11c1236dc0b0816b0942389c7328e8709a23cec3808da7034e013c8248ebb018201e43468f190e1a3b1a044ce65204e3b3c016800f0112389c2628eb1034202247138eb1098a01646c280530355068602c8d8502c2382425480530026344406180bd1d76369c2d78f3703de06e40e7817b026e068414584ef08fa07fc11486970299022602c8d851e7607546d381b9009e022405e80790d261a2a813c00f002201646c2816902de389c7328e090096011c7508d97062a3ac402c8d85204e41346d341359da604d46cb90512089414e1848eb0a0a33ac402c8d85060e3b1a822d0451d61413e0d082190275411602c8d851a223b6475d90271b4e4114767816902e205bc7138e871cca382403581cb1e1a056411e824108e2412e0a0813f04320664145504580b236146888e651e76389c0b081651c123a1c2548141027e06840cc82130516073c79b5027805e02f48224ed98986015401780c30357409c7c941359da601646c28d11035638240b7816102d600cc7678e271cca3a1c79d84d11b4e3b640c381a70e023ac433e807f0e1619fc82280c11d7616bc0f6814f09de09b42478201026919f602c8d8505ee0c0c17f867ca08b013c8224ed980b236140d58e091cca05bc76781ef0b5a3b62824c5af03dd06ae02c8d8520963a1c0d58e2702d24122825c0591b0a05c4824ce651d9e411e0d187848357344473281ab034604fc7dc847108e6084c38081c50032055c0c282410515411603f90279efa01e20d5c2190355017602e822b204d410e25981409ff707d415382569f9f0a6c78147ed81da03423c2c4a9027d1c1e01e87ec83930ea480441338e0e0724099470d877a0b4a02cc0591cc906ae0d5813a8cfb3aec75084a70ea103a67a381590282374409f4087896a050202cc0591c4e019c0438785207e3a8433e8ec6810f016471384e71da6019c0438da71d62016c03f870d1f9e3fec6cb808920863aec05f80b503723c3411480f901d23722821cec700b2389c033903f1d4236dc7fd8d97006e021c6d384e71da63ac403f870b1e320ef46f982d31d9e123c2688325208316bc278503f808a0c840424ffb810e369c02c8e2709ce3b4c758807f0e163c640338db7008202143c2832506423b3c76386fd1d411e1602c8e27010e1e127fbc4b5027d03a60438da700b2389c2738ed31d6201fc38782271b6e033402d80e91fd30f6c76342cf834604fa02cc0f91b923ac46db8ec7059e021c6d3805909961c8c1ed870f044e40d4115903e9f1f1c8c1ed86798cf21c3a7a2c57d03d90b3e76382cf1d9e0c1475842cf9d8e0b3c750867d85f63ac2167c2cf1d7616bc17b80871b4e016408b8db7008a129c3bf875109e201946cb84b71d6237240448037057603341ed867d0e260bd2167cec706023ac2043cdb700c6021c1678ea10efe3b3c02280851d623b1c82082f701f2372402f83db0e461c3c1139035045203fc74381671e8a389a167c2cf207d1fb61de872f05a50b3e7f482f7010e018c68887ed1c12010c1678ecf1f1e))) (q (q (ReplayFast.packedGroup 6 0x3c32121c25f05ee0a4c89285070cde44ac15b86f30f1218cc21b81ef01fe36c46a88e5f0062037479e8242a257141c149825f056e1bcc3c486330872443c5df51258cde4492894c2d506cd449689281ef1cce2fd4893c51514dd4496149825f056e1bcc3c48bf5209a447c5df5123835e4486109828aa23f0a6c880c443220144762ba848ca237181c2465119874216da88bc29321f6413288ac44f0221444e1ce86aca21f110c88751118542029c0d9510f85424402886c2af22171bc47739104a2130a4c87d873a8daf1b5c813510784be0ada167c047059d4416073844f021d1dce28983910ee64132881c29b2203029c084504d8a26413287fc2d507a943f60fa90eea1f71e4434382b4836306c40da817b03d943e60928192a1ef01c406550f58aba158c24650f388a60e02878c29b03ce04e42b2c17b035d157e2af856509190e6e17c839a8ecf18843b35031863a40c202ec4cb00b91bd614986f4a1370c1c84d4fa3861a3e8a2dfc3110b7d3fbe17e8feea10712c48414fd786723f5a77bc4b91ded06ae02a81aaa0af0aa482b50ef853a08826d3c1671b4d403618e900c825f00ec0974ed986063b620ccc16f03311c3601e870c8ce304643384179823205e2366c1190d990cde15e83368da30af436850ed88a21922261c03f098504f6259813c9ff310dc7fc50178626405a6dbc03d1b6d3fde0258ff6a0d711148354fb180963ec2875c623054a191429b852708560ebc24650e99dce3b8c873c4510c92043c872c5f501be0fba871c431071a118a823d047031d43863c890df8d0e3d2286ec29f0bca0882713c44d1c4d436e14882aea1070b8c2219082a1b311447738ee3021e08bc32450d7889211827ebcfd706d143560fb8ed2a1a719bc78f43e787ce043a868c265056d433e0558110a18b11847a8cf510c913b4e0ee81e1011a3b4a5a3c387018d0576035815c951b2d244c2827708ae2a34862838f168e110c08450cd8a76190a546c2ab151a2614058844b02221adc34e80c701323b9c3a0827708c6432e21681088d131a2408850c9873e1ab2862c2ab151a26140588b490896044435b869d218a26141c38399071e2d2c5a38567218f0ce41bd50c58132031c4c250c3855615a432d468f8066125c347414980a60522818c4952062405a77bc4911ded37fe21d8339039101763918dff00b943061ce85eca17f01a407b50bd80c60df2364c0610d913e5e00f8f968d93132c3644f219e4218ca85dc35d1e5942e602390b8a14b128c852504f8096413a853c5a309a2429a85cc4af035a04fa039c4cf00e51d263a48384a16f0c9c042504f834a413a3a8c4b30ea141062549040a16b015437f8f73035542ce055837ca1631d441e850af88a20442856c4df1e1637c2855cee9056542a636b86f683ab0c0c0ea50a7894613c234bc3db0d2d4276256804506424272852c59f09dd428e2b581dc9d4311447504f279e4e14fa0ccc0550331428627f8f88a13f12ec271509d86ba0b9a84dc05502d601f284cc47b0a89425e1ec8696a0fb112c83e509580a240d239cc43d053e1ce233cc3d90cf2401209ec21b027914b61fd899e8a47148c296848c92b7257c1fd895a9fcb0b141f646f588663f92372c6e50de9424e1d483cea1230b041618366a11f14ac290848ca11b17742f1848ca11711f423885eea1130ce48418366a10f119406386a18d421d2a842c0770195420e25882e921030294084507f884a10841f7507d8222065e35884608327065c1378192a0f73b8c77390550222152483cc0ab070941de2298d2f070941d61d48ea788a63efc1f685f501be3f0a74bc39f0ce935ce74b8d7305fe3a9a839ce291c5e0c4c6a1507185f20c3c6aa506f861e0c346c1506d9d32359c18d8e9ea0d70a943205023888a408a834cfd10439409e1489026a0cf114c1c241e38af2077e0f1828103bd41962988366a0c715a483150578c1e415a58fcaeb04c22c7a831c2ab0cbd3b7676e8648a0c31b640e0505f896604fa82ec4d702ad1d560bb8754a0b70ec4068505980d63c3282bc0f304ad4156228864aa0a738cc31b8e36812f0d0404b50518132063a827c4af027d365e2558d970a81413621c86329e5f02ac797504b9bc2399c824c4af0279411e139820ea08b12cc2578644a04f05dc0ca5023854a3c6a39dc4390e75400625590229f57053c7d545258a5e14942464ff9852e175c3184ff58a9e192a7f4c69f0c613f961588ef39de618ca7f1c4b105cd3f6e0ab857306fd3ea626a81569efb40b43854f679dc6192a7a2c1fb075a034279bc1611c213c461d483ec9dab051c11c4ed380d600aa767c54f0ee13b1e07883f08d030e443404ebb8a663c6a758c78f0dde11723b8c7710c953a863248ee502213a1e7b785ee9ccb18045f646ed8dda1e6a713c6010c913876259813c9c131e3438e83569be7037c2fa82569b9312a409e4d85813a02c40888f670ebf1a7435b469780a60c1c265807d1efa0bca202c3bd080a3ccc01e87050e191a4e1de803d1e220b4a044c4a900f3010c09f405980b23614349807901123ac402c8d8506ea3aec1818e650ebe022479d8e271da61a5c02c8d851fc63ac23afc0591b0a1d7c75880591b0a1a4c02c8d851d9e0c2425e8fe50d2e016403e8d8484eb070c36e82748b2b16542784db787823fd234bc08900f2) (ReplayFast.packedGroup 6 0x43bc15a81f10de2180c771867120aa43b43b790149dab0a4c82f4b4781623d243788ee713f242bc5fe4a5780c602124fcc9f914ae07d4154862505260ad437886f31dce1b543c4829d21de0a2c10e85d102ea0494318842d080e042404c818f022202c45134a5793f22d1c14982b50de61b543c48a57053a431c82680b1144e2aac28a84430c5e04242e8809921f2088a52bcb4705260ad437b869d0de61e244fc862b0402191c099829d1daa413452b85150c66101c7754a57949a295c1cb844322a13b5614982b50de23b9c30f8ac7166a29b4118c10b02ee08c483041918a2a05dc0c849f98c4a27e40fa82a905360a4c15a86f30f1243bc145821d0ba2067486549f9968e3b544fc50c781622b1a76ac29b05260ad43798789220202c4563904d155527e65a3862b0402191c0998293056a1bc43798ee70f12446431986310a0e1744877828503da44441d2815722ea41344fc4b478ace3b548a790c703ea43bc14e821d09660aa4149862b08ae198430385e9056a10fc37b81090d3a02645a3912ca2b7115c32f514f9daa18ac23e50c78156115c74b80b122e5414610e8443024a414408450139dfe1ada7edc4571eb70e7c86342318462180a76ad13905263b5415a82930de21bcc7738789223218c42e886f11dce43bc13f866108aa44ea774c2af1dd2043a139c6e30db2051c13282729dab3b545644ef587523e9276ad13905260ad437987890de23b9c2fa91190c6217442478b370de21b8c87781f11daa2852719c0b9202538ae0fb8ef48cab04dc11145bb83ea0a74877821d0966455409f8f4f008e45c2262c0b12229055e82c8fda82672ff409984570742159c0ab915a84870ce48a7415782662ff4581824322ba123c32a8b03048604cc5fe915d0536159c22b83a10c4a055c7de865f04fe131427584e91c72168c7ad90ef043a170c08e917a898b0a6c2dd85b3034a08720abc5670afa0bdc8c3859f0b5a13a47198e3502ae13e470584c50aa61db43888f951c554626055837ea30f159c22b83a1012a02041975185883604228c1c265166d09ce76a8273038146063cc800f0f0106f671a8e0b037a180a8bfc2d5212545f6221914ea2f745f424685e9087e3bea8bcc29b033a0872297c29b0a5e04e40da515d8742159c896c2a908ae44dc33081f50c4a0a748778f05043a12cc76d85c888fb0a6c15481f50c4a43bc145821d02720674084843f0bd211f4303825522f2095a830cf4902ee418437850f18bd2088278bcf170a3d19560998bfd0caa3d4c1558569225a4572074c1e721e203a28b8c417021144b60f3817b0f263c2626b91568cab2ff41218b030caa115c7a98a6f22123c22893c43b2251417e77482b49e13181c0fa8625053a43bc10e84b322aa17a48bd88bc9cd30a748778109043a029482f481984463fdc1ea465583ea0aac3128ef482670a4c1218b0317fa449c3378133225a115c15a865f0de609fc13b878917ea07b41498e6921de08742e884b30c5e15fc7a68e62826719bc09981ed0a1f38e4247cb3704ca2852099d1710caa195c33786250c0e2fd428781eb21c20a4c826881905ee150c784848f095e0b5c25181328a1f07d414d8f05051605fc0f684d305260bdc8be90e10a1d45f614d82208a1f41342e887470c5e18c4287842d1df6123409c84a5026545c6337829322e20ad4379878908ae197413f828117ea41348be81eb10323c2425590eea2fb07b414982b50de61e2487785d10c5e141c7d4911113f145ee21d8efaa2e7289c8848aaa93f32c94555917313f145e60368158a2ef05fc1455175958e2cd45099173828e099470551718552115c32e5127a1a62ff2481c28504f640ea40ec28504f6088240cd1271ccd173e0fc85ce8987206440e848c8267378471c8e431cc6130c01f816d026523fe47f8903091945be5de910914d945b687d8632a2d70a6c21f8109035a088a8b4cbe5209a2ed27e7c33f0a0903a60bd829b0f2607847e781af023e0234035813701d23bd423f916783ee00aa3fac86d04ca1fd2121c24316e545960e082310215457e04c8108a23742e411245c98c1a446a121cbfd1606090c2e4915ea2c7115c8635161884a0dea8afc56722bb0e8422b915ba18e453a8acc44306cd455e0ee914b03c10cee19d833d0309455615586250c1a181c81dcf0520760a2a8a9c0470f0945463ce8108a29f29bc8848bbea29b01ac803514b80d63d1a8a4cff7044917262e48b72a28f05d40da45c98b920e842b3837f0a0e02ac149825f056e451637886f31dce1e248a1d1190c653c961558f24a28307e414545c9a26617242b38457074244dc8a084eb0b5a13a47de8f5b0cbe09fc14082a906fe0a6c0559143036a08943cc85c31f2d450e149825f055e1bc4773811d091a181489d5141874203fc197513f887222e289ec0b1022144ee59b8be701ce042a89cc0b1159144d623a84710c31432e8658630a233101c0884de5887e04222e4c29b0ace44d488c84eb09d216ac22b91370b9209fc1408651035e047410d837b084a0cfc6f245c988ae44dc14d86250cc203fc88f8f0522460a140bf848d0b8617241128fa504820ca289bc2c306f5448e14d9122a26b0e842dc51338536189415581e702f606bc1098ef4a26303e4197512f80920baa121c24316e544b622b8658a2570264065512580ce)) (q (ReplayFast.packedGroup 6 0x2ffc23e8a71052229ca0a9c15317f9190e2bb8f2e82a7054c78f86d282a73ca414e84450212026407486d30c86349c33682ab1e0a054c2bc8f5308ae3bec7698be50de61b545da90e714de141c14e844502120264148819503de05d48ab4bb58c16135c5da4be5856a0a445374bb5976a02ac0f781de976b1bdc34e86f11dce0444063844f17ca0e445da4ed388ae3d4c2bc8099088a0a748b183391da60d8434d8645210a0e14773908d0156182c89d4ed388ae15e48b18339070e41e40634153853a111408480a3013e0aac715817b053a3c14222857908ae3bec0158e331da607940d4815321cf1914842908c9e5303a43698f290c87190c78f8bfca10b060c7e7438b87164212598c42507d91b668b083ec8da71b4c36c86fa95130ef472f46d9853a11140848099166e2fd456491390db2031c1c88bbf220229bc148817721ce0ad236cc69b0d3a3b9c36c86f702160adc15a822b04de070251dc0df079521b619f856d0a091bee0748bfa8da70a740748bfb088a0424895864320d6408c2ee85e30a422ff4283809910da2b24537829102ee409c37d86d290db21b44358a891476123481386d31dce13147de860b166144ae5fd85330c86408a873c6f10df73b9c05886fb0822044231cc6391df64232830cefb1eb13f6e7a9915709ae0772794d0d317fd39a62f290fe9a4f18943118bfe97d7159c8ad4a7397fe2b2c82b8be9056a1bc477384c494cb198c78f490588ae3a5a321cbfd0cc62fea118c5310c8503a6100862b052608c412f80e90c8e19a415986f10de63b9c3c48a65120a07bc8878bf5209a2efa532c0e90462097c14982b30de23b8c773862b0c8e19a41358a6514e629bc8848beb166d2fe622983a921cd2fae7138bbf17ce114c2b590af178302ac74b4a7384be0a4c15986f11dce08040f389059b6203ec07f8dc51aa20334028803101aa1a8c85780ad120a24240064a6581d208c412f82930566286637889159dce04ce80a8ac881d318ac10081330462097c14980e90cde0adc37987890ee607b40f7910f1e3e2fe48268bc08ee713d473180ff1aa2397c121c31d173103a63158201026608c4135825f053a03a415b86f70d3a090c2b58f29173a29cc59d866914321dcc03b910901562f0474b80fb01fe114c69380e717d5090e118825f0c56080409980e9056e1bdc34e829d22fa07a408480ff0132090c48a89cb173a19a450c80771aa1272e22b856706f524561c39139018d1fd602483ce81d3097c14987f50ad60acc37886f31dce1e245fe8625055603a23fac25f056e1bdc34e829d22721fd244fc0b113951fd650a8b990ee701dc06280c901320e2c8308108846308c40fa90ef053a087425985d10ee61fd2287c0f7020108c63158773046207bc28742318ee60a7411881f521de08742e884b30feb0a4c09f82b5008e1bcc0848789085a18c2118d12b046224543b98293056a1bc47738ee314ca44243fa8b2508a243b4713810f0bea39d45da47f58ad6110c1cf8e691fb609fc142847f0fea42448ab85a7113d299651d8e2708a243b45329071821e17d473ac0df07e1227e14e81090ad60e7c7ed80a51cf20b0400f889f1cea0214838512b874208c42b5891505260ad43788ee721f93f6e73481231fb543f68c490aea1ab3444084491584621dcc7948913122a29cc8848bc10ad60e7c7ed505184fe0a1486a4fdb853a110c08480a51cd207dc797ce3306fd1d8e23680dd8ec61a8a06ccf3d000b037400280d89e5329bc8848bbf1dab15a47ed4df3a1da37cc0874b478de60ad23c8c12322cd1dce118862b0ee6191c3c8866b05362d1c0fa8dd1043a109c20e8423085232c40d18f28968f0a4c15a829b22021bcc3c482930de23b9c228810f01be3b8c87685f520aa152485780ab168e413459a8e2720ee2f925a3cee3164a41dc7138bb4944f415479790ae8f2308c40f387730f22374430d8cb08f23079c323862b0f2127e62a4905481d3079c0bd81e101d202ac28391428ee70a6c149862b040204cc4fc8a27173a2fe48808bc10ee6137450c4a278c5608c44fc90d28a1f19bc28749f98c560804099823102f6079c4fc8b9d053644045e0838b08720a4c15a829b0de61bdc3c4869d0c66141c50c81b300ee44aa4fcc625055615a4074850703ce15a479280ab0526451415a4231852618ac4fc82310cd63b540f58e39168e2b345638a270a2a0ad437886f30f1243643178a890ba243f276ac23105260a6c15a86f30f123b54563904d22022aaa76ac29321960a6c11889f905262fe47a486f30f1241348808bc0846327e41188ed503ea0a4c82882b50de23b9c77190f9144e44245559055215e15240559119873e0dfa87cc29321970ad43788ee7202941461498acd14e63d2488481770de62f0436a829d20a13b5611881f521de174414d910105263b5415a86f30f1218c421c8aab0162446255fc62922ed1bee77386d922ca180a118c6fb13f20a4c15a86f11dce3b8c1188acd144e2a248848e2715562afc82a90af0a9202ac863c4531d2d08c637d89f901620a4c15a86f11dce42bc118506188862efa118c293056a1bc4773861f167608c4539501588a244f23c8c6690a1d1bee4fc8293168e2b3454490150f0e1e4486c86faa02b114476a8111015a0a6c8808aab0872061c2be82930c3e18cc318850b0ba2) (ReplayFast.packedGroup 6 0x814367462f8f121454825862f041a36c2509c1ef01d2284c5368bf7024e45bc7fc8de117aa3ee670e90491f723ec48d44ae381d22b8c07489e103de2dc452181272096141c28a902316e9477e70e90490c7d28c6147829114611a061498680960303a45808ac721970a3c8655111851e0ad2866c1a902112ed6149863295972ed456546df80921e0236dcd4b1a9a0c146a34635887e072213ac5352221070e0518108832314540bb82990c3e09d40e186db0dbe1b543c486b90322044410186348dcb0a8c866423983e60abc3728238a157098485551dd85460a2a8edc4b10bdd4766257853ca28f04948a351d78046007405d45eb8a5214e42e445c78b8e17aa8eac457091a17242b986608b9b17341d881fea39f2dcc8e78b36a3a707f412a4fc783e6083a59ac4171f8d289e7738ee3144d2c965928b35209a2ce277ec1f304c23bf28e8c1fb04ad473e1308b02a3933b9c77190af20aa02ac8e446858d0a0ada8e6c5f504b9472e2288eeb056a02ac3788ee71dc6043c876905501be17d42a4825ca39315240f251c78b861852099c2a90265471622085312191470e2e1908b0c2908ee300823b1c4d3c9e2558f26a38312a40a04d919b223ee46f04df39dce3b8c6f98285144d46fe2298fe09b1305ec6c485790f2546f60b78e84810f012c0434efd855e3bf41074b17894a17aa56ed1bd15ba099c58b51bd84c6099457151bb836606bc8dcc047208546de023821ca23b15bc88e51b583ea09ac20240198032003c05451b388a2043a8d8c29f0bca10f432251af80823f128d6c3a1235713a419551a988760db421283d2a34f4644021821ca2c715e48b151a580da07928d1c56b1d2d452614e914907a535060b38d40a3430624317519f89521294111448f88a6123a8cec5490156077a8cdc48308f618628ccc3a91e470b547915197895614fa8cac4d70c311d363a6864aa3270a742028de4a32308748bb813ea31f12bc29f518d8ae215dc246423388a243b4119810ea283189c8a04f43808e088a6c7c1e103b613547a34d2388763d0a690cd211a4602f40608d8ea317110c14e908089ef170c27b85e8a30f0ec4215518385220ad28bec45321b922f645c88bd005510168bb8404a2f716643ca4df388a23b9c7718df2a2ef08742598220a2eb115c8b9c5671eb541e619c839f0702157483c4635880e18d23afc75f018945c622085310c89063e0bb818ea28710ec1b34f5589ae18525ffcf5500f92ed65da8bfe9a7f05b47084d3b895612942d94d299a7634a40b68d3ea0f30e7c1c08563091a148c2588366a0bb109c20e83ce83430d440d04f37899a41726efc7190d3a0d5c063833320f10f9e22783e69b9b15b48a14d2b9a56377c79b8d4c9a5734ac0b4816f1b9945961c383269f5703bc7d55161850a085c0d7515d853606b4084515b9aa238540b08de09a5734ac0b18d38a2a313542bd514f9c1606fc71a514588ae197c32e856d0b91450e2b9908ca2771344277512d8a4a3f3e7e7848c9e130ce482b4da18af207926c4c5791e123d4a691cd231b12030c6d0512b882e106c1c251038b5643de2c9837ea1cf304464d8171194d34866918d21017e352286ec339070943562148384a0e33de4277905d899e19827b5cf6b0f3206ca82bc45306f5409e2f4822484df09bc6a040e981d22dca7e0c4530db13cbe21f91029e533314685816d19053c360b88c269dcb13bc7bc84cf0cb53b4e26786149a23113c71380e71f812fa66138165192d2f9607c82569783386c6a0816b1bad19362fa864c8df705ec0ed87930156152437d90ae976b1dcc5fb4a8983c2076c26a8a1980ce3d1a48ace591caa15fc72b47738a9e405437dcee520a91b7622982a90c1e04ba35fc2a917d51ab605384430d59123e3ca83ec869f4174786806d07e109be69b81631b05070614986308267183c330412f8ace1982074c0e9025e097c135826f056d04be0978be5026604bc37d829f088a042407486470382178c1a781f5080b344410e434f81d209be3788ee31dce114485790ed20aa043c05585f50a92037c59b8e2720ee2f9a0e0c29f088a0424877822320d6191413f8285008e19b429885a70b1a1e040f0412f8df60a7c222810901d2191c88080a3025e097c15b86f1122a054c336873920d6408c10d85e30352378417587731cbe36c472182f7094210120a9c17b053e14cc0f38645043606ba097c6fb053e111408480a32202061c31180e90c8e08040a985d10bca178c17581331ba207043369023035206b46d88e391c8637848c1812f0d7e1aa454480048383188c6e8829f2202188429981e72046123c15b90531b5638a43798bbf17ae0d1c1a783b908a21baa0a9c29f02a504ce37d829f088a042404c80e914320ad415b826f02661adc34e86dd1592285489c80c502ca07025a3c6f1056d29ce2fa90ec94e315245e04911a1ee0402369c5f507e116ee7138be908fb114483890ec86773fdc1114153888a088c08481ad0c8903a60748d27053a054c0fa826b21de0874259833b1ba211f422290d488fb07d414e8d27054e0a2c6e8826b043a43bc2598bff1222455412a81d70b750ed681382910daa2d1a19dc0e902a611f46938bfd03ea09ac877829d043a1114084804721ba0aa482b828b22f2023c81b80a90676115c1da825300120e1223ec26b03ea)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c049867108ca1d2c343866308ae159c74b8a93047617cc8c18293120328f44e340dd9b8236b46a58e591cae39540668031097213e406a80dd0aa51cae2b3809306fd11ce8db8f431fa212ac25285b682bb03ec6d18e0f0e5606fc72c409381260574109c535073e1ab20aec6631526024c055856708ae05742d881e7042624044c584730ca20252480c663152602ac338844b04e6044477386f1056a0a4c51e8941071e27fa36cc29321f60702328c06900c60402239c5b10ace115c07d86d882bb024c338815d055636220aec663152602ac239821302ba19443318a930156159c22b837b012a10940348063020224045114a3da1a22d02511c25f01f60adc1f7898a842702ac565419f9ca2352470686a51c59057622b85670cc60a7433880930cc20dec212809500d2106c084819f050a018c0ae8a9301561894068810107da097c89182131316141c2cf86f50a9a28724eec38f210d067e33086250516067c0ce85b7044a0fb479b8fc88127024c15580ab053a198c2b3845722ea46040848a17152611ce1c3827388961a220dece551a960c2472340938ace115c14e86251e0a02ac3388663012616b42d8913703d23b540e3828b03ee38cc0de847303e22774139829108963baa239c083065d07c65b283fb169906f654980d1815641f2049c56708ae198414e8671012607c414280d108e63f6c2b3845722ea4604084841b14da0b9452b918102ba17d405585670202037c565823b037a09cc8c186f112b73b9c2334273938a099451e41bd837a256c8398d8d153a027451141bd84e60adc1488c99037a1bc2565c663152641f2239c093050a159c22b866104be45340ee917508e608ea536c3a106f509ce4e282b70de209cc51e448388961ad2239c0ab13b906161c789e681a3159c008800f1fb602ea049c56708ae198414e86251e0a19c4331828b113e024c07d8a6d030a3b5405c878102121064068802b091211fc7f28618830b11cc241818494db198c14e856708ae198444f825f0c4a0a2c00480930156191c2be8201001e00b48c580bb037229b41c385ab15262b2c023810908320fb43958abf13152b763a58687056d2b2e549825f157e15344f14abf856e1be43778a80952710cc218842f17612a06225846294db159c22b8661053a198c5368047044a40742e185e9094a3e02536c29d0ace115c0848a1788360dea509c111141b3b9c5a3498b88960444773874108c627844c5838f16a927861fb8b6493bb0adc480c6f10ec73b9c480472b9b8236b472c80cd0ec60352338c29d0ace115c31281f505520a2c78286610c0e18344f08de5087e3bec33889dd157e1caa4eec9dd08ae189421f8efb053a0aa40fa85670cc23c14212833f0b92179c8a4467183ea0a2c0478f050ce209ac12991b700d240ca4f0c56708ae0aa43308663141911ce0c2847313c128360fa829d04d6227a4f0c13f204d27762b389d588ae0e12480c44b022123f62128384913f08842e18755a2ee43c2395c29d1bca10fc0ce8efb044a179c24646e585220a4c4aa46e3872a0e3c5c446db937a269439d89528d4f111c1f1423b8e5629144c88a970eaa2d6a11bc293138d06ee83590012045064621e8f610c81062e77386e30c06042c0dd8236807703a401d41299b163ea432c403b8076062c15491cf055604a20c5c6a703162b7436d803a83171a9c01d862503220a8478f845703da197411d82470ce238e46d2821103151a9e01d89e113aa1a9c4ee82610db73c7c094c1ed02511a9e4ea89e1051e3ce4506844f1e3e227c77541918d4e0a9401d8f1f08ae197c2a4819084b303bc0a782588d4f00ec3128f051e3e115c32f865d0a9215b42b986a703211b3e1b08e528d4f1114830414982923e1c806469f887e424a338c0090495064689c819083ff475c0ff848c83232fd45818a6f159206445fd462f851e3baa00dc01b217d16ee21f83ce847738542dd8e3901fe456c6a8823b02d2398a2ddc15f02ce378411d8e628a9b03fc695446f80ee1b6a11dc4a91dc9006e010801b017508461338b7283ff3e5c01280ba831702c45404179824e3762094c26d1c7104562e581fe81c31a7c7fc40d781ce08ea01dcbfd01d22c0c0c581870c420a842dd86e5088a41ac81185d10a0e18bc0dc8b73051e0ad437886f31dce3b8c3708bf50d9e114408790af21da4154056854b0a9a28541338b3703e63bf407085f90c06084408a803b025219c40bc846f0d4e0af415f88bb01ae10d438a46cf851e0ad4378817b05420a9c8668a268c5f07b43678a13051e0ad437986f70e321a0c3b98e5f021236c4555809907220d542df85888b77062c31781b911fa2dcc14782b50de21bcc7738ee30f1224048878b250b76389c7fc904d22d22fe45d54901a21e2fec14782b50de61e243788ee705423fe48268bab08a2043c8e5843f0386037c0a78109013e3d1445e48fd85422dc447e890117ee0a3c15a86f10de63b8c3c490ed20aa13048808bbd087218cc31885190a16174c3a7462f95960a5c3678a13056a1bcc3c4910f209a18ba509c77315251b3e5808b70838710fc15081c28c5f1dcc555418b81d22c0c57181ef01d2062c15291df1bc228540938a6e83170a3c15a86f30f1207bc31080e91426062c5374205854e37ca0c5c62f142e049c6f0904b1b2238740c58e6b1b62) (ReplayFast.packedGroup 6 0x4747b586550b6e0dcc1b78efb0d82033c71946558b5613cc23f86430c7619520ccc02d0536001433484450212026400d85330c8a178c055857d01f6086c49a85b7070e24e40cc49358b563fc41f88655926a07c47db86e3126d04de14d81370caa34cc10e4bd597aa3a6c17f8eaa9a9304840d74d3d97aa358c69cc2fd1ad52f5618483151d1d2d1e218842f16a52776218842f154d06666ee8d4b210e39540cc8e4692870ce44a1829d0886422411149d5870e256e055827291cf10cc21788e6833f067c395818492871c048ac47ed942e042231dc3b10fd900b6002801b005a19a41cf8d38805b006c016838701560014334829f088a042404c863b127307c449c8937926e031a49cc1c704e524de34e89430dee037c15b825f020118ee23287450d3a031c83e81c7886210bc4d0402d803602ac0028bd5005a18ec2d385ad03d2073c0e381cb053e188c22281090516191404c821713aa061449b810101be250c063852d1271250e4ad869a926f119484387412392250a31dc02d17aa0a7c2228109080a46d43c0918104fe0a147a181dd22ae18dc26885b6805b2f5401685a703d2073c0e38093853e188c222828b042a1912016cbd50036001401685b70c7618dc04981f101f6097c14f8b710212004488d827f050a07748a683f11a5a289c5a3409380362f5401685b70c760a7c0558936805b167c4ee80fb053e111408486450f02178c7e9821b005a3fc426883f11f6e1b8c04949dd81560a7c22289378212026449ac9dd1c95061649b818512690b8e79682e30962088a69cc29f088245c429890889a531294254821e93bb2d544ee839517112d565aa899e96cf10cc2178b668e7f18045b6401b803634a400286690a660e8414d8a170c8a178c356873e9a670a6c8b04d31886210bc459473f85d60ca200dc3a1065e13a42cf85ad1a520e840028785053a285c17b86690c8a177408487810672424482b91b50e7e04048c8801b0246414239fc25f01f6452c30980ab0e7e154c15b86f11dce42bc696cbf307ee2f8239fcddd1c1e391c6a58e5d1b82058439f4d2987420cbc00283a1142e167c2748011210a19a4692c015002e328e14f8bf9a11a191250bc417142d2fde22490c497ab00143344bab88820d9a5b8c4450a6614c43c081088d8319a430d86c096ab0e244d24b25895e01e23f6c1f70fd92c06238909895c710cc21889a68023004400780ba959712b48974a9d81ce065a536c04301091ac6358810e832f112c0cb810e947b17243304a238086295a10cc2192241278631281f5201527564ea8a2313c2058c0b78d28944727540b881671a51278669681691b9d27564ea89e102be05ac69449e19c2e05846ab49d59bce37540b28d32926f0e541c48936906b20d44ea816302de34f24eacd3102d2374a41ace011af2058471047f5850a09ec112472b8e56382c70881711a711cae3958d4d02ce350a395c16902ca38c234bc0ff0445154e4f08b6c82af12bc11140939b7e38346a48e450006058434b40058ace055c2d8837f053a00146f281570b6245d404981e7106a1caa049c29d1bca10fc2b3845701260e0421283410fea02a2049c29d1bca10fc2b380930aa5143e14882931051055e2b3850f000a055c1d089d5084a24024c5c4330381240621f829d1bca3e941e785e70ab11b6e2198431179119c680381de8a1f115c3128005087e3bec14e8de50ce2159c36d898b039210ac2a983ad073e143c0e1872b05562402287c3ad1faa0064287498b853a379422b8625087e3bec04981c30e560aac71589019e0a38ca395c6510f311b6e14e80051bca02ac04c843f0ce2198c12f80ff0db6440441a8387074216942d5913320b2240439582b71a561bdc77f893e92033cb410d83d4906b0a7488081c301fe10fc2b384570aa63b6c2128fa5079e179c2ef82e7065e167c274913303fd1b6e05586630ace024c2a98387073e16ac3c09181008e3d4c8a686db0e57112c0888ee70e82118c36fc43308622d7236dcd2b143a27f488489c48aa7115c1bd4093884a0ce436f83ce800b159c049800508e716c41bf4459856e1be43778347889611820aec29d1e0a459c14540dd8d0e441a002c0050cc6115c2b380931d2e2a4c33880dd1e4a055c1c383a103e2112c13984630e961a1c0ae83470d690ee63778462847714b44d640dd88ae159c0498e970ce20a7406e8f5303be135c4c58f4681bb001433184570ace024c74b8a930ce20a7406e83b9070e08ec22584630d6a1d2c14882930d0e24021dcce97053a0e0420d8341021211cc05440dd8cc6115c2b38e971526097c07f80dd070e2afc11d40dd88ae159c74b86630702106c1a0810901520124016823b15260adc37886f30df23b9c3c486ef15021b6c22c811108ce015c05880c1015a0e3c1ca8d451a4a20d47fe40058126159c3958f25030e198c22b8e970ce2191c2be820101ba055c1c385a50b5611943a08a9300090d1e1498a3d139d05767a48a3d01622502002ce2f1b5a328c72c8e571caa13e424884b90aa61d943578f3d0cfe147c0028f6d1bba090471f83470772112c38a41578ace0dfa06ec5670c8e15f407d80ff02ae16942d580dc82af191c0ab80ff1b5a352c018815c8e57115c2b380931d2e0a74331872b05563d4c0ef81e1050a227c803898b870a00648c2472b8e56)) (q (ReplayFast.packedGroup 6 0x13e42bf851e9dcb334471f8c9c845b08b44ef4edd8b62309a76bc59919d13aae01a8f709d530f647ba4e9d8c4e189426b86129cef0bf46db4e7184b608f239ac0530e6a317a735c6270c4a184c30a83d70452395a58fcb1f169939767108ce89cb316ac6744e579df22dc272ac5ab184d394602381a30f0138fe2d48e3e9beb37d480f4e4b896e15f471f8cbd1fda3fca364c6290c4a15ec0dc86c89c930d447bb4e3f8c52188c71f4e47860a306a720c6290c4615f42bf8c1f1c7f06948c74e3b863a3372716ccf90612306a710ccd905fe309a70ece1d1836337417f8ccc9c3b387460a83071991387617d8313182d385e65c83051969384670882fd060a3332708ccdd06223322707c0f918ed383665a8061190d3806646806119b537ce3148627023a0b0425a848c9bcf12f425f8c8a9bbb12542498cd494db019c5364ddb871a144c23749b99bb626e428e89a29bb7145c28a89a69ba7125417e8fb283170a3c0f982af03161bc22a7c54f0ecd36fe1cc80b11b7d370614c851508dd36fe22584330d1128f61538a3c9b1b0ce479f4d6f843646e26b3cd671b1a35ba134c2691f9536466c88dbf1d5a0c0c75a4dbf860e0c647544d919afa35dc1808d6e97832f040b2815f1a6d363674983131d59359e6b38d7d05fe3a726b3c2fb060e359a6c4c15f1c2934ce0d18ff69a4b068c8a94b7189963e3259ac44d1dba3d22516c351031a28b24cecb35133a0e244d14b35872a0e3c5c34a87950e3b5a54fc4491b19265e1c98399132d2a1e76483bb1d45282e0fa826b0441280e0fc918d20a127d614985151de6460a4e4c5870d061d124a1c3f908c9069e29381a6927314dc2f08644926f368c480c315061238ea347c16f0d1d23f6019909a8ae315c484248af8066000a3bec44521d51cae14a90468cab110c844463988a241ea237c4331e4111ae2248d8908c108de8c18236861b358c1868d78849b0a6431841bd886210bc4574159823e376a0a9ca0d215d04de211837c805b12c41754021816241f200dc02d0b5616c401081530b4a16641d0839f070e006c002912b01262404171829b0212027c08080df026e0de4334861b1b2234cc8bc828b02b2077c6e8806d1e8e11fc015863b139208ec5018dd508de10bc5c94159855a03cc1268a0a82a700b42d88021053616ac2cc83a1070e006c002825f01f609ac3348199088a054c0848099012605640cfc45307d905660ac81f11a5a08ec501893708de02c45438d11153d0566232874b0d0e06f2016c01b005a166c1bf40cf85360474027c123043900b602780210536006c0029101005a0dfc2c6856b0ac615741bc832f0efa0804334861b1b22328c31c801f08a60564235819e805b008414d9101000a09ac334861b033214cc2228d9102a60de42db821b0ac615741978fa9127200b4229854d1405013e00d90f6804300140108655009d024e20f88fc809f0084002801b009e1634067404f966a40e41e885e50cd100860108dbf012600142ae85630b32163414e8669088a364469281090bc6177419789430152008c01290f4804336fc049801b000a37046e9839f0b620b8c08080df0042114c079912b16e2013c13f828503c20d3c1c2872b084a27d41f585f51f850086080829d2256042400c80209bab112c358c6b108c5374e00d837e804300848da80f69b9f10c42178bae9b8336fc1d0832e9b7f164c00d85ab06fd2dc614e8b7088e7048c2394dad87a20f3c2f38bf980920b9a565c365159511ce14281f91f9d06fe12883ea8127024c00d80050cd246c42f285a50b1a3e946d6841f0701024e0df856b0b1a0014334829f088a042481b8092837f006c239801b000a0dfc1cf83a10b4a16ac1bf83870cd20a7c12f80fb088a09ac6c881090436420c00c81bf03e22fe480383f11406112c6968fb708de0adc37886f91dce3b8c37784670c92118c1ee842f17192fe60f8854d17f106fe12f84650e961a1c0df900707e206f25fccbf91aab10c421789f69aa7354c17e8d549b47390417f8e489a9739c417f8e7683573bdc7f581aa809f36fc72a8e3f1a96368c723804f1fdd36fe72a8d4b02e238ba505c72b037e280e50189e907ee27aa501c3fb07f2280a4fac9f507f6282a6a3c48d02fe44b269ccbd516a3358c69c8d78837b185c0de8e5d056e2c4c39f8b509a8b35346a282fd1a8d36b6212841b07a1364614f86449b1b3d442314d899ece1d026a4c4490c912fe650f89c51757112414886b496e3101408449c99caa38bc6a58e3f02e20c544f84939853e18e4322493588921ad20dfc1df1cb2352c71f8e551b46383c18a81bf02d22722360cadd08c90086010801301510de608e8d4886ef1114322401b80360de42ae856306ee15ac2c680050cd20a7c8eb86c1088a0b145fc42199a5608646538c1102d2321241ac42308520dea32ac5a5019d0dce219843113fd0dbe14281f522ad0ba614e8de4819f46c4334401b80360014067866883370c5474a41998a6646c2067c29d1bca46c42f28b7100920f52016c835030a392a00dc02d0536006c00286690a66033c19c839f088245c45d5836b0bc6012417440cf805a033c0f380050cd214cc14d84450212066c3cc80690202024e13582ad0125033e016829b000a19a422281090146026400d85330c8a34cc2f1861b01560664080821d0ca2) (ReplayFast.packedGroup 6 0x1fe3338ccf000e38ec0a6905d18be0ef44f483450659001e71d8667029a189c311800701b6333c60e805500fe12cc82e8c5f0be20ef410d81010cf232ec684816504a2324203fc66701b6333c0038e3b065a053420e8427079a01fc68341a1896609a206dc4bd000e38ec0a680db182a05a46448c9d1dfa38fc6698cd11dee1d5c7b98f9b0e46335c1288c7081b7036c25e86671c76001c19686270c4606840d5849f8966086c82e85f0835738ec00384bd0356141c71f87490c46189465690310afa11a63358cb0835738ec213841d079a199c003832d029a06ac03f8cac835738ec25e80070356343c63a8c1e835738ec213841d079a199c003832d097a06ac2348a23184511a60a68429083a188c1dd8b9508d214542898a4b1c2e2e02234c3bb206211a20d5ce3b084e10741e68667065a053477e81ab1842308c72083bb08d33b745c841ab884e10741e684bd029a11a40d58d1488d3053403f41a1a1ce304c71f8169199a321c0d08cc1206215f42bf8e11197d06860a68429083a12cc167905d18aa0db40d08c3081b7199c71d8007065a0534214841d04be05c48738c150e9238fc06d84b3059e4174606836d181206861de83511701036e60a832d083a109c1e68c2300ff0eec5c940079c76199c0a6804300fe12cc7ab813f068a036c24a800718aa059c6288c531c7e139c0d18c6118c630ac77b80390341036e0a686671c7601fc7ab8345097a32cc7728167191232742738cd31dee1d5c7b9872318e209447548cd6800f05343338e3b008601fc8218201068a1bf437f8f730e0a1aa406d800720350d166678c5f077a03e463b83db1f1e11a4349413b87b21af433c407f9c76199c0a6807f199e341c707849f07b61a4c62f407f9c76053425e8ddd027633541a2872318fa03f409d8e3b1bba33541a28cc102ce32546568e3f09ce343c03f8d14868b05343858f190e1a319209dce3b084e10741e684230276037c1ed83ed0cf904ee09d834501f20ff6635816718dd0d1671d814d07fa03f46358061189e0d1437e43fd81fa31c209dce3b097a04ec28f814d1f1d04ee71d8427083a0f346ee83fd029a04ec07e8c7f18e20eec1ec8f310cf119f65e7851f877606de1df8c568277108c71d8427083a0f346ee83fd07d6053428f8e3f09ce06dc33e87110eb63bdc09d451f98e632ba0dbce3b0846109c1f5841d079a38fc273867d00fe04ee68b86c319a501fe6ee8043029a09f41438ef70afe01fc27c87590d5e08840a0813b08e2061c0d181b70a3e30a41a88c4687fb12f471d814d09ae09441fe872318da139c0db8c7b00fe31021fec427084638ec12883ed0bea12f41c3814d0c46189438787111e661d6c26f8bd117a63b941dd83fc97a712f42bf8f8f0776334c2738c9c97a3094463c8c6d0afe139c63d43fd87b62f4c1fe8bd108662a7a63ccc6d1c7e31e277ec59d1c2139de7b986290c4e1f8c24684d71f2a322272ec6270c4a395626b82470c2933f63858f1919f9349669284e09c8f27cc4f485d713a138ee71d8ca50b62340271dcd011c5b188c312866a9c3b09540b289d89c2f068c1b64e118c5218940e691508e931d2460f4d25984e05a464b4cfd9a3a336473b8c68999b32f40b88c1e944705a464a46678952199c511826918e7109c20e83cd084617d41f58c9d194a1b0c6564a238cce3274213841d095209a41e686670c52189c08e8caf099e12346528cad07762382333c4a91c7e16bc27784cf04d2199c33ec427083a0f3421183eb1a1e334467d86c300b1199e25482690cfa38fc2d78f7909de133c51184b722760aec27c866719aa33346448cd70932045c7cd85c11ef9199e2d786230c4a31cc3338d0098e712a42d784ef096e31d46394c8f82ca3e6263ad0b5202d31ce31186250cca3472511c14d19a633f46868d1709363e6c3858f190e1a318a3a4ce3f182119f633e84a90852108c192859514460e1233ec4a9084610742138c151caa19f461184ef099e0f3460d83eb184a1b0e1dd83d9179d19f625482698c4e188c82e85e8829b0bdc0a682691e5a38722cac4cd0b2916861b38429083a38fc692836c86cf10a420e836921720d9a134c26905ee13d42d0915303461b0c33e814d193e1d2460c830118351d26181830719d51b0e13482f709ea168485c814d085210741b385ab1cb91686214841d0d863fdc1b485a106d91b0e144842904fa107429a836b0b5e06ca134c269029a307466f83071c5909a60a68269061238ea134ce47182d0536021814d2382021c1348e1119bd09a60a680870086470413482fd1e4109a67088cce829b3bfc0318423085205341be422b9df23cb20a6ceff00c6108c00f86290852189c08e814d0456337c2548f37091908ae77f806518e6019c64580631892080414182871bce1d2412f81670456094c49980b10d85053677f820100ca019c0a683050e92323c63a822b02ce09a23a4c2f7083a109c7088e170e021b167ab83d0829b3bfc031806500ce01347928749192231dc79e81b91dfa132c115814d0d8a089c67c902518bd3cf679e859d03d93cf621190d48e933bfc03182f70852108c25487489e4b3bfc031842308523c946538f37899a0e12792ceff003e18a4313811d1be612342548ccf1e430bec67c4eff80860bdc0424efd81fe32ea77cc429083a413c699836a9de7))) (q (q (ReplayFast.packedGroup 6 0x108c2598ca1034a0b3c6778c3706a200e43818761026e061c7798cf1036e32340b48167017d04de259813f027a010c65b8171183102fe60c8f57196d0176000883500b6000402e859319ed017631484cd0852108c312857b06fa074c650405b81b600041b386290852189c2118625023a12bc02d84a9099a123400b878500ba02fc2bd837d03b2074c65482830c4a0d2437d88d4817f165c2c98cb080ff03fc662405d8c52188c2c5853c80b7036c02d83490696017468190b91871017602e84af01b6016c1a585bc80bb12bc06d805b06920d2c03f800106ce05340d2859b1a0630ec1678e510966312c67e805c80ff00041b38429084606846818c3b04d216f202dc4af01b600041b3805b00fe329c0d08d03093605347088c91026e394428f8c3880ff016c0008367029a01fc1938b8680ff12bc02d807f1c2200041b381a1000e10a42118585192605a460f81ab06f901fe000836700b606840a6813700fe01c405f407f99520cac2c28b8680b712bc000836700b60e6c85c81a51872151403f8c28873712bc1cd859b194e12bc1cd859b00b616f6000842908460df403fc1d9185e32140238007000205a403f8c108737016c257800700020d9c21484230b7a06dc1cd85450bf239446168169035630222fccc4302d2059c60580ff18891516214842321650e6e2148423187209a602381a30f020df202dc57d095e036c000814d0852108c134839b036e016c6818c910936147e397803880b7108c2148001095e06dc06d805b1be23c643ac80db092a12f4000814d189a06ac692439b8afa05342cd839b194d09a6257858d04d10e6e25e8495215909a60008367034a32c205fc0010356304202dc05b017e0e6a0d0c6290c46476206dc00106ce18a43118269199e12a40d080db19a106861348ccf0002332c3148429084618940d0857d0b02334c64e8509899a15ec0e9837c83430684257c001106906862838269199e12a40008ccb06ce18a4144862704fa0474266848d002e04fc0d08c3303660d342cb88c2834309a466784a9034104de214813684d300046658367029a12f41348c4700ba1c443ad8c9d034a3ffc66841a58c52188c25781a50a8909a626d8007000206ac60a81691912076441a41ab808601fe03190b680bb016c80d40078002001c1b386290c46017466884af0a7a20d42c68cd880bb00040038ccb06ce053431486270c46189408e850700fe333c25e84910b0a13843ab805d0fc627cc4f389ef0a3a0d344e18c33034616dc1348e771f12335c0d58c8884d3053420e8623084e12cc09c83d31c8e335202ec07f00b906de0ec837c83573dcc77882bb022e3f2c5b885fb0c0219cc510850b140101fe000814d023a12a403f86290c4e1f8c2468155899a20d203fc4a90002001c665814d0c52189c08e815500fe16046698c9d099a38443648c8883430b3c64e415599b2164c41a407f943613a43ff848c800f00041b3807f000e0d244fe4007834212a403f800700020d9c0a6811d04d218a4313841d0c46109c1e98cf302aa0f044fe8a090fd6144c24684e91409068603f8007007a00041b3814d083a188c21381a109660f4c0d584bd036e33cc1e08a0913ee144c7c841b79ee23c2c0db41ab99da341c1a483c113ed068603f849b000e00f400083670576053431486270c46189408e81a1035633b41a489ff0fce1f945008f7713f6142424686ff0b0212dc7788d050ce63e242698c911a1217e47e541ab834201fc000836703560d242c289fa835701fc24d8001029a06ac1678c3700723c643ac8dd28357000465041a180fe126c003803d000205342be81a1097a13847c88759077a3c647b88cea834315f403f849b000e00f40008367029a189c08e8ced0692279c3f38f7706561c0c0218761027e061c03a90f51a0901fe0d0800720ba00040a6807f09b60c9c4f483bd078233fa03fc00720ba00041b3814d0a3e06ac1e089e90fd60c9c03f86290c4e188c08e90b9095e30e424684e90a79147e13e841d22bd0d167c48834841718946818fdd00b106de25e85851ed106ae68790b9187905564f483bb19d500e601c8e4881b714f42c5883480ff12a461d82cf195101760008326800f00041b3814d18b601744f3905d000e27dc62e832907763d5c632405d86920d2c63090b91855001e62e8c550002053413e8623050e047482e8007096612a48bb8c65064e391a003c423084e001c1f58c6707b2283a003c05d07b6001c62784cb04a2314202ec6290c4e108c213805d07da0944628807f16e2317c388875b1b4d01fe2678e6a80bb1fc44f5848d099e0c9a003c6270c4a0f5c1ed8c4f04a231440308f931ebe1c44114875b0c3a369c2678c5e8003053471d800700fe12f400086e702aa1d5c7b98723189e017463382511f2a314202ec4bd1d51000600084b30c4e188c71d905d0be2086c03f84bd000e05343148423084e047462b8cb301b60fb4638805f07b61c8c02e87f10e1e3224246822709ae40d41178cd681b700042598e3b023a0534333800718ae03e41968c1500aa40643458f731cee3e6c66b400180fe12f40038e3b0cce05346ee800119aa138c3ab8f730e4631c40db8cd5084e10741e6814d04fa0a1c4f4832d18ae03f406d8cb2800338ec00083bb077a3192000c07f000e053425e80011fdd036e110820b13a5) (ReplayFast.packedGroup 6 0x15402c8cc31f3619e43898711076e1a443ad8241201a01f41ae8c87199a3e2477b8cbe80b301540178001010e086c62a80391be6053426b8c87201a05a47388e4b193500e60008ff7007200bc62e8001010e086c65c8df3096e05347968321063e306c67c8cdd006205c402a900280730a2413e835f06ba06cc05f8d00805f000425a841d084e0f440258f40800f00046f98007070e134c41a40078846109c02c800707d6283a003c007005e00e402d80011be6053426a805d209e01ec652405d9926059c65e405980b6000402e8089209e016202ec00100b633ec8278ca4805f0174017841d084e1b1202ccce107b2016202ec387000212d416086290c4e0d1402e4089993e32bc1ec8ca480bb0e1c41a83870002090477c8ca5000237cc269838704823be402e80bd18a50176000802f1be6134c1c382411df200e40438201029a022402e40bd800200bc1c382411df200e40a683bf195a02267ab807b993e326c64280bd195d01766568493193e321465780610b8240143bc85d8807300bc02d800100720c8c681904f194d00e602d8387000237cc0438ff7029a3cb4380822b0072327c1db820104fa108c14384270442329c26784f507d614d41058c61027633ea01cc0010e023cb401784271eae1dea017c001005e016c670904f193d00be02d8387000237cc017822b1a66413c60f8c3b007232f402e8d0d03aa33340b28d0309a2324a02ec4cd065d00e600083871df20174120402f870e18a400082c10c4e12d41a2802f0afa188c3128468805f016c0008df3005e00e46548ca7217213346178ed9195500e61c38155183900be60884db0002016c043814d00aa00e473880c300f600bc04440c380b6030c044cca9217230ba02dc08900b630440008ff70a0e0a2413e805b03660e1c00380011be610a4211837d0aee018c3cc405b870e00046f9815500020e1c77c81170c461894332805b17ea26dc09bc38f1785045e0008ff703ce0e1c77c8241045637cc141828700ba0cbc08b84d717ca449208bc387000208ac1978ef90482017408b842305061894143842701f2094c1f68616822f00046f984b50582189c08e90f509b102f60b387088113141c1c380011be601c404480bd0456036e274832e817b00041c38df302aa00041c384b50582189c08e90f50b6d02260388507070e00046f980bd01b604dc08b8088826f160465384cd1955036e0008387045637cc06d8117899a001a06dc071065d02f60388507070e136c2c28089865e00040a68429083a109c7968701045627bc1b590e71ade1dea02ec001096a012c20e84272161016e2c28d0a807301c414482830432439a003c38710690006003838706ce000401c805b19c100e60008cc900ba337c0038387007201c41958367029a10a421183491d56279c78c81690eb2322c0db8ef719c5017601c8001199200d40388007070e0d9c0a686290c4e0474254805d19c2126c1a48f770e061d84044818700ea338c266848d0652226203ac58100e902260008cc9000e01746708349007200d40a6849b1eee1bfc77884a9057218a4313811d1b921e1400b848d099e134408b8ce719163394647821b196901760008007070e0d9c0d0859f19d100e60008c9f00ba000460b8089030e33242548007070e0d9c0a686290852108c312811d034a0b3c6708c3509360d2401c87030ec202f42be85810a12338a05ec6290c4e01d467184cd0b2e230c246405d800e0e1c0008c17008642dc00383870852108c85e405b834a327a003c001000e016c02e8cdf0952305c192859501b6338a02ec05b000e0174000814d1992337c15c849b095202f40d58c5919ca36dc37f811719d216ac2774117896e133426784d119c6339c64584f90b82045c33940bd80020a0c1438cb5017a133c2688ce7191609540b2822c817b000409b8cb50952017431486270c46047424680bd100639643fc8513073a1f9a05ec11d0c4e18a4254848d000233240b28c9f1916168479d82cf189230d41a880bd0f6d04de0a681352082327a09accb505060a1c26784d119ce387464540bf8b6238b202dc001199204f4003805b017e15f40008e2d19d102fe000814d017e338c65a8cdd026a04dc272413582ce076205fc05d092200040a68c17017e3c643ac84df0976379c6d48ce680b704f426d8007000205340388ce300b604d40d581d283b3327c77e8c8a83a7339420e842719ba0cb41e683bb1dae2e4209ac00119c601c426d814d196a05c41968ed713dd016e01a805d092200040a686290c4a15f464f8efd1916379c0b4805300b632d42648ce709a604d42bd405b800205340d58ce500b6337209ec13d000d06ae3138623093d04f602e8001029a332466e8ef7026f1d6478c86fd18b1036e02185490852108c52b8384817f0004664814d1eae33946db8c5880bb00046708e3f193d016e7f38f0b0dcd001e66d800180020d9c02d8007186e3284214842304d1001e0008367000e036c02d805d19da02fc09e813719de12f40a6849500723c643ac835119e61074311842718b60f4c1e08a531762145426f413d834a328209bc18701b6000402d805d19da12540a68cef026e33c427c857f027a30dc1a88f17007104f602d80010346328209bc05b0002017467680070852108c0db8c8d02d2059c60c80ff196d02fe24a814d0852)) (q (ReplayFast.packedGroup 6 0xf847564367a3062242192c7270e350bf61cc86c0845b0c944944219889208620e6c739033219b20d1c39908c9059e1f08d1e82b311240e94155886609320a6c26f02c205bc712413b82e205b469b401f8f16007c0af8d3e826b23841fb88f4822f0a240a6402990ea24a430088f4803f382c0b18e30802f242c16082c50b76007c00b81670a9234c43b34025886210bc09d401f8f92005c2248167022e15241c7856b1072192c3cd86b92029005e08b8135112e045c0e6813502ce235400b85930b3604d4160837105820e247268e3d05fa391200bc117026a059c46a8017071e1f5a00bc1cd1ca6112c08b813502ce235421884630e961a1c3a18789039a00a400f8017058200942c88597056e3af40aa825f045a079c0d1880702b242dc5e041cd822e04d40e683a1010e22aa0aac155204624ba0e6c167022e16642c781cd03430e1c0d041cda0460d9a0b3c167022e0b0c16081cd22b216342c88e52839b0e7c08b416785860b041c39159022e162c29a8507070e059c09a82c1039a1f5c1ca8371864e22aa0e6c11713f21e6c35c81cd0fa240542b58850839b27e43cd86b90f2e1e2408b84330c660a643d290150ad620220d9c9c908c9053600081ae828341bc836413b8b7622ca08bc495022e0dc40e68efb087e242c1298549010e121424d836708ee14f41c382c10cd6127c4488293028204ec7648db91d460ef4475844908dd05062a4890b092a0e1c08b837104a6021c242847f0af6126c1b3849f039a3bec44882930cd6041c082843f08ee14f400b82c102f606d40d981d10516050410b814d150e3bb446d41cd9216125408b837104a61524043848508fe15ec24d836708ee14f41c382c104fa0a24000866b1a26340466c8ce91906127424f813b035e073464b870718d1127e3b3892e8937094c1c3839d115222ac2198766822f189424a854906e2045c12988910f9224644648681124912562a480870922228424a86f10e82242c225887b2306438c407889905860b0422180a706d112567718ee71216021c161844b02224154055837d08ae12444554493a0260442248c47f08ee0b04277832688130984147910c87cf10241f3447b88660a4c24143fd870e0ff2234c433052617ca1fec457003e0b0c0128f7b06f50f4e4ce838d132d0f0622f835d8e3a1d1209ac3250c4a04d41b382c308ae159c1c289d506b90d661ac82b2877f00145f543bb8cc61afa1cdc53120450d9e2198431119d0d7616189ca86a341ac2d3864486970a8c75d41678882059a17cc2f9068b352c6ab432b8de6436a192c45704a50c8e2998564863f0b0416285ba86070a9408442f99aa60c2418a8e6c85a719b401d426985263fa2070c29701c1094e31184451df508b674c83511b2508ae1cc846284431d0c3c48ff88437099c15b42198866118486f874a84170e3c35a41d988661b620eac6f103573b9c77181aa83a70e3c23141b7889206ae32485f507e2069606f8466834315243b3416785860b04832415591aa1cec417414d9232144c464413b8276230c28e88208277144c28a8810817f0d842a04087802e007c17b808505ee11fc23b82c1010e02fc06184f10b56359a061cbd5060e0c741898e90817f021c061814d0b5602fc09d414d8582359a09ec455085502fe16080bf01130bec1828d64810f021c044413b85822d4209ac457022f110c77d40c388ee11fc17b80c3058234f42768d78818711dc23f82f701860bec18884f11ad903661628fbe81870bdc23b847f0582358c6af830509e2359205fcd5f017b0c446b64089858202246b18d6b05f235c2044c2c101120c0c1878e8e81130b0474a82ff1d49021e04382c10112357c1808d6081130c2c17d8d68810f0c4c1608319060e3a3203dc3250b5e13d202ec47108f6150202cc49709c1015649b8d44807f17945054039853214542198632805f28545fa84dd1731001e01f82d280030004003802f00aa0edc01c4055805e001c67580011be6053402a8ced099e134402c4055805e001c67580011be6053402a8cf109aa134c02cccdb1c0219e467a4055800e00bc6508007005e316c0008087040205348278cef1dee03643ac403984823be4650402f80f6017402c805500720004043802f000e37cc25a804b029a3d042e882010c4618941db82d50112285450f8a1d06e6112423187430f1207044f1408982e2059c6068c17181e04ec26b8c2480f7017402c8055000212d47fb814d051209f485d8559036627c405f8f0c80bb01640008087005e086c025814d08460a0c143832114da0214380806513e23c441298fcd07f9016601c8001096a3fdc025814d051209f421180590642427404287010ab201940d98f11017e2e5c674805b87b6320202cc001010e00bc10d8df3029a016460b8cdf063e04d202cc001010e00bc10d862704fa188c143875500aa00e400080871be608040a683b700b20c7c62f8c1d0276342426b8c9102ca1cd202cc055000237cc25a8ff7029a0a2413e90bb0ab227c40d980bf1a1613445f4405580720004043802f043637cc0a680591826015465d84cf09a20c7c09a8cc31c1a1c041db867880b300e40008087005e086c6f984b70096053419080850e0232d403283b71f1e31ba02ac001010e00bc10d8cb5005e0004043821b18aa304c0188039096a0b040a686290c4e) (ReplayFast.packedGroup 6 0x4424433426384c6099c432432383ce0c8a26cc623054a3c12266c66d1e35132e3078f52899302c40a94421854e079213dc5210992197c20b84211e3609ec28244c984ee0a0478d841b0a09131e10f8f34897f182c1ed44bd8ad21982103c5e51ddd07864dc894b12a2144c4aa41db83c2081c0ed44bba21e0424222853c819303243508462896f02246af44b588a64302209c35308260f12257d05f2279069e0c181a6893f11140844303888a0c0a24ec539035206b400b821c893717948b591b0892f0fe4248c39508c91236218838f09051226218851d0839121687484250c7111fe2528f1c88ef111c1b444738c1618140294423889644f220ec29322d91006152844521010ff619c82a5088a14ec78080a72226420c78943c7a0420f1a04bc17b013e02dc04b43e187523efa1edc4550cb10f662b9856d00a50f3601d87bc86db020c040802a86d744d47a6406589a63c6c27f807a800f12840328f83000d0da6217846085b30b64052836886cf006c336435b850e188c13e8001043a17c21a6c04915960bac2588644802f005c501431f802e28f2182c0171a8d0c0600b8ca285f7005c23942f5802e1e420aec01702b9064600b819085e7005c2f542ed802e4752162c01723190b0e00b911c8583005c6e64283802e41e212dc01721e9095600b914484a7005c7194249802e190a116c0172075089e00b8902843f005c2e44209802e4552103c0172141063600b852482cf005c3be4163802e157a0a5c017211d04c600b852281fb005c846407d802e3d8203dc0171eb1014e00b848c8057005c0154033897e014c0b5803300fa125c3ae4065806640a202cc61b00b1018650f8d1113bd017e2a38fad079d016e2688a1880b300046418ce900b2342c634805b19b2128468082fb0e1a1bfc7b9805f192e01845b8900507ae052c68f405f80ca33a402c8d0b0262340463480011906016c66c84a105f61c3437f8f7300f6309c1de8427083a0f3c7b1805f1b5232040b38b8c80f7000464181611f36325c72e8d1e80b7005c67480591a1604c403284a71fe2347c2638c690002320c31486270846109c68083eb07b201ec02d889b0e1e123411384d1192e05840308c2701fa320411a903480f7340402c8d0b19d20c1c1808c2719ee01ec658413180b2342c0328423084e04c41298fa1029504c6211842707d6283c02c8d0b07ae052c0988d1e8297189c31284cf0c2504c667483d91a01017e21184271ec60fb202dcb7105e6325c02f8f631901016667480011906125c680830500b2347c1ec82ed0002320c13e841d02c605bc64b822d184d01660328001190601640b1816f192e36a4613405999d2340418280650c4a397464b8e6b08e2016430b82290492016c72b405999d204c468c8d01060a000464184bd00ca108c21383d707da2dc407e80590066309a098cce91a02189c2118625084e04c464b877719d234041828423084e347c1f583d9172d04c618280011906125c0b180610262347c84f8feb200904c603080011906058c1828497029608a40c640598002320c31486230e161c4433f875b026201640c3857d0afe14fc6894065840e342c0328c270002320c3478ce8840f33140008c8300ca309c13e82871a02081c68e821f04122bac1838ce8840f005c12a8d1f00ca309c6628d010002320c0b580330c52189c2528207091a13446749097192d081e12a8d1f00ca309c66280011906047c64b86a5040e31a212ac25319d2005c12a811f0c52189c1418d0b09a2096c24642838002320c032868f184d09561148cc50002320c0328c2702d6325c6748fcb04aa1b1a12dccc50002320c0328c2702d609f414384a5094e34a468e8e210412274212ac25b11fa3402032c0651961094e31386251da5063631386250ee901961298c97031a331412a804d00ca33a464084cb08021b1c38882f507b6340212ac27d083a3f7c084425384fa1074116d1af021106360c68cc50002320c144842904fa10741438f2902be31a410e8c97040e46bc03390a7187e40fc68981b506da28b466c418d998a000411682531e52342c0c68d1f09760a0a0c6c01719ee18a43138255192e047c8d784e709ae123461f818d1a3212b425c85831f46336212ac0011906125c25f825485070004641849704ab138c3ac867f1eda31a2129c017045a33140008c830c52189c13e841d0c460a1c2138253192e057c3f082551a3e133c24684a51a52129c68e83cd1c8d095614182870bea09544ec4253a35e429c0c6422d99ee34041808ce8831b344c67b800119060a24214827d083a0dac61f81b5069a0634524413582120f3c1e8804909620d6c17340d987321ad2043c127032500a656591db0c89005e014890b002e021c37c86ef07fa1192043c891002e191c7a4822d124900a64858029063e04d2014c90b058a005c22a83ed01be119c773874108960b0434f825311ce0ff42314017802e021c452402584d63fea00bc8911252005c242847f08ee0b0c24480250742415c1bf8835015607fc8578ea11dce00a43788367104e0ad46e8828f10bd009606c8025073a1242012c90b05820b1401240d9921624a42258491070e118c3a08ee31a9217d406c890b05820b141f085bb02690f86494890b089612441c384630e823b9c7718d4908ce19b475683e111e912561478f6486e3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f401388950fa624ac7a486f30f12029c46884390db210742e88507036a041428a88631ff223a477788fb12260e3c7ae40278b7a07a40138893014e21f421c80a710fa20cc3d890151dce1d040ac8884804f16f40f487c5004e243405388cb086205643a08ee70be1009e7a486f90dde1bcc3c481e90f8a048c08e82a1014e009c04c85350db21744112856d1082056441b4535886644fa013c0a7036a141c01340a7814e14d40da407f80fe309a2fdc567120917e622584ae8be31f3480a884c8bd70e646e045598866001422b85590de61e245da88230a3a23148b191d71d2d176600a8121003a008c15587df02ba049c42a41d188a2047c090826521a2344450986f111ee02ac7738ee32392114c8d9864903a2024c87241b58242047415081b48b9310cc20e45bd81761f1226fc11f023a137a2d0c1fb20b516661d58d8c86c711541d483630d3d16560f38f0286ef0a941bb4035806a37d2271c0ab070e123a11cc28f04710d6e21d84e2860f189c1ad42d988860b62044c307011109ee331827a897b0aac25e403f853e00fa2c7c441127109f62528fae844f0a04113411784fa045a2bbc001190508e6130823887170a74202430584b60c121b7c27f06dd0bb615482ec849312041244289813a0e2a12ac2a904a9089e144822686470c8c49f454588aa3d3c0d384728a130ea40cf4323886227f41918a0f0a120dcc3118dfe8a7b114c8d1452383aa460a191c43113fa10bc1918a068a1310bc50344e78cc608c2191c3730176101c21684e70a6246c4152910f204645c449c86630bb6278c4e289d7143e0a4419184af2306277c4e686f102c615c47738ee300fa119c08890ed02a2037c05591cc89cf443c1b9842d03de0a942008939060604fc04c8509070e116c1ca839909ce27bc16a900f0c6e397a284c50913c6460c4e245098de21bdc37c8ee70d3a1bbc23287fb0ffa0fe423389f1018e032c07280e3015a2ffc1ce88ae89cf0e541cc90ff13dd0dce219840706e6139c50885091442443c4f289c705220ad437886f91dce3b8c37784670222352482a80ab07ba1524232838706fd1426219894106e6101c4f2910f138e0a4425782b5139e1bc477381110156115c8d190d289cf10cc2178a0909ce41d451044e7886610bc50484e706e509d60bd827486b30d6423041bd854606f2282c62323b913c6091811d0c6618b414b85d1044a215226cc2ab0515009e00a801d004e008c5da8433087222f225dc5090565035e0f980d6864742ac88241bd8a660de206ec2a3064502ee05d84d8819f112476740bb897602ec15184870902047c08e853d06460a9c06780e910b22214489886b00760a3c13084511a223bac15b88ed01561bc42298ee71dc643a428284250e7a419a067c4bb01760474151832309e2148c067887d112a112c43288890862438c6888dd5153e1d9c3a0888101be17d42a48ee7022202ac83b40cf817613c408e82a30646148c25d844b037a118c2bb874b01ba033a0dec0bb09e212ec21881bd0a8a0ea425d8481091618547df45778896118c3a586870e821ad415b828f10c64364429453d817613c425d82a302420474156853d0a6606d404c85770ada210441988370a4a20c22b6c58f0ada21f41c783ee8adb112c1f784af051e15b22c7c859110a432c489453d8976121c2408479091614f42c7884112261dcc47f458f817613c42c783028b2302c4139458f8a4602642bb83ef106e2114418844b0862162e14780d88aef09ac06744bb81760a8c31184f10aee408c29984ba8af7112c28fc28f0d6912ee090812305160aac24384790a3e12ea2bbc0bb054613c4090862302460a2c15586630606147e04c851f120d15662ac82b689e30a8c090811d0a76029c0da446f823e04748ad80ff08dd02ee00a8023060602a419c81050206120423c801d091613c41188531073e403c05d85771f0213cc3bf84e30af515de1818015004602a427880bb020608c42c58593023e04742a685768b17121c2408479091607fc88c40bb802a008c18180a9020608c426c801d0b3644640e780ba8af700a400d80e889e307bc00a8023060613640548623023e047427882a70556155c2a687f30fbe1f643fb87dd100a112c14880d91a2210bc3f78dff0fd1155e240847909dd13c600a8023060602a40828103090e120423c811f023a475c2ab84570af615dc2a684f1073a0dfa2bbc58b0fe5155e00a802301520ce426c84870902155c835864506c215da2abd1d7002a008c054833909b2155c811836106f9162e3ef87d90fb616162258583852212ba2abc3390132121c24085570aef194c1bd45578902047c08e8387073a155c2a687f307de1f6a1a8c2a5088a0d422b6c859071e215a2b2c44b1b09098e131885504ca214a2afd14f1b3d1566438826110b515362a6801e8a8b219c4688d111169108608f8121084114fe055879c8a7b20cc3d888890ee62252292c28f0919147e28f87c50a470e3c1cc88c08a3f1f1442483ef884602c480941a5834a0fba28ac123023a37e2284c6f11dce3b8c282d0af233a415227ac43308c113b6224864a89cf18946ff44e58556047c09090a288df047c08e8de11b1238e214cc2990a2a0e4c23744e3874644a2270c64b0b02118a26ec92109ba216a26fcdd91a86058470544dd8bae237226dc8771016) (ReplayFast.packedGroup 6 0xfa618f83dd87ba43b21ecc1d11f790f3628385d106ed0de6283837686db1a1c8c1435b8652129c197431f857e0af420a86bb021d0c4e6fd905686130a4c159430587ba2cd2180c60f07e10bfe15f82bb01ce0f9439686bb220900d62508313006904be22b812e85e71e244c5419d833a02a2176d1b10bca446a0b2ce851b060594712427982f609e40fd81af0b2a011c01142c5858a3a7c17f8eae858b0c541848e9285870ce4152858f080210f4311842b0b32052c1d6810721b90b060bd81e723750ab6299866320450a3615e82bf0dd506f616a843b0b7606f47ec83ad075601ec050821923550a0e5818bd70bae2fea137c4cf09de186481786150b5a0fa432f42639dce15ac12dc39f21f90956218815884a714cc00d9022849f35440b28e14846b09fc78342338df21bbc3788ee3089210cc27085c8802b00542a2422d802a127210fc015098d086600a836c83ff00541ec41d1802a11ca032c01500c9005e00a8016839f005418f41b5802a0c120c8c0150601063600a819082cf00541794163802a0bb20a5c015058904c600a82c2824700541604121802a0a0a08fc01504b5047600a8254820f00541294105802a087a07ec015031902ee00a8166814f00540b1407d802a052a03dc0150261014e00a80fc809f00543a3404b802a01f2015c01500f5009e00a805280470054015401f849e190200ec04b0ea10056013811f020e047400a801f003a122c3e280bb00462c5c02784df1c6e1dfc1ea84dc809f2234083826710b5008e14e87c50176009c08e8121023e041c00a801f036a120423c84ef0b3e06bc2c980230c363c1433484e50552098c027884123ae157a027c2a9004e120408f8107023a005400f847909de139405d81b50b2616ac44685590209008e08e804f002b04840538023003a00540da861b02ba048c08e829d044a009c24081cf214a3b8423c84f30aae09ac12f811f091607442f480bb0cc61ec43d187d3055a0a4425d41d1823a009c0908ee1002a008c17481bd0151073e0138107023e04742a640a7814e22320dec35b084a3c8a053c25f036a0adc37986e10daa041c08e811f004e03fc69585570b56120485280a7017606f41bb83030f521e8c2e880990207049c39540a784da009c0da866909ca029c3e291d7020634820dac107004e11ba083c10701761e82083c8010fbe1fcc1b981b50fb227d43fb844b0526009c08f82b50de23b9c771811101561e8425787db020e077a0dac027083a141c1508378831316b42d1902282c310c46ea4141a0da050475c83151aed05365e08e1b1bd605846ae41139c46380c0b08d7c820f15242b39055100901fe0a6826f1bae05a47034027911a041c013807f0ad606d4089829303ce16f415a86f11dce073c0c481d111f6113c882811110f202ac21041d180fe0e7c013856b1e11073e14982b50de2047c09081d123920a9c0e784da83a320b488488d0839f3b8c77382930c3e15f40dc90af21da415411980ad0982180c27e85550eca1b3488488c4831301fc1cf833902263d243788ee31dce06d4013856b03ce047c09084512392043c87682a7039e43cc0e88d11031220520e8c86b10d20f7410c41899e921bc477190ed08a23b9c08790af0df21bbc37b86cb0526187c86c8d11046608d447687ef0c0610cc23185c9031203040b941b580fe009c2b581070226079c08f81210fa61e8c7a486f10de61e2439d87b306720e7c8e482a7039e1eac8798d110f71041e03f80271e3e169c09184810c4a11e424582ab045a044c0f38487020e040c86481b5110a130c88488b8836b01fc01381230902189423c848b055608b40838f1f0b4e040c86485b103ce04740da87b1101a176443e838f000506d603f802702461204312847909160aac11681071e3e169c08190c90226079c0e886f30f1206d441141d1804e048c240862508f2122c155822d051a0ad20dac73b1189044e013807f03ce16f42408479002a048400e848b0246047401187cd100220a40898625055624341168f1f0b4e16c40ae8107020621840938003072a0e3c45391131195044e2de892b0b7a2434013807f0b7a224c0f3882923061bc408f81212392009c03f85bd1126079c41491830de23b8c224864b0a92143c3e682a7039e21dc2468d111196431c47b407f804e16f41e681131236224c40081ff125619ac03f81b5054e074443b407f823e01fa0dac7cd0a2a224c414850f0732112c7758483230602ac21786f10df2238c7738ee30dde119c23281b5125641d487683dd11ed06d608f812105563682089c1130f6206d41e6811308660e6422581ef0542118c3a1878909e2144c887887c836b044c444407f8aee01fc64b4113879a009c0dc81130c4a06d2089c2930866044c3e9891f08960362089c293056a1bc47718433083a1b6424c8113089224d43258d4909f2160426085c10f3e1d3a1e6c3cd0b7a19ac0ffc625004e06d6155851503dd01fe0af816100fd051e058862e804f009c0f640a78c4a0aa4782402783d206d43ef88330f62009c3128487090211e424581ff0162029c0a38865055214561508f04814f1ec408f8d9d0b62366c442838f014e21f20dac7c50b7a07a401382a10c4a3c14154810505260ad43788ee7014e241c211848d106d04163e6884d100221dc05882651426112c486402783d2)) (q (ReplayFast.packedGroup 6 0x15ac773844b2312044221dc2b50de23b9c0f38275177642bc2b58f810156440c2dc442b8b92141c149843308961ad41c380d917de1384477843b0d5a299a208cb6d07ca26cc2088ed5052610862468bb888232db41f289b305260ad427086f11dce11ec2258387022202ac2bc845087cb2f9c5b689b3052610442be82b50de23b9c27883e508960a4c2118421085620fc21d43e593660a4c15a86f11dce123422583e509c913c64d9821305260ad43788ee7091a13962118aa888232db44d9829309ca10442fc8ac089cb2db44d9910f09c310cc149846f0905137e7da875289bb127425144db85560efa263c43308c63c5439d44c382e23502252c38f0b210bbe2aa82ef094912ee3138f4a80d31d84252400d80d20032005c069001512960348716894701a439b44a180d240b224ec0690cf5122e034867688f340e41d6810684eb079c13a446f87320e3c5db445b852e376a228c4570ce910ee03484331e92107436c86f1093214347718d4920aa1704260874e886b0a4c2fc442b958a12bc5b7442194d6289487c8a408823112c6df85eb144909e607e8278841f10443019147041d0fa676f8ff487cb433c2fd411782f60a9c6e886fb2282045c0a880fc846701a4228828f056a1bc4771864b0c9213040ec85c90466174c2ea8dec87c708cc7a443d98552183c14643c1894e07fa1d1c43d009618f21a9c3af0b9d09ee2ad827a863f183c25e431386720e7482b42bd8cde00ea146c45707c501a6034890884e30264181412f873a449a034c271025e0e8c13883c1025e01a415e828d085e10d4224887f07fa148c409428d851a01a215fca7307e10af6472842f07ee23e4146c2bd070e1124310828c857b112431082bf057a1bb416ec64b0c9215242fa83128577133c17f84ee80d3249c13883c1025e01a4491428d88c60a343a142b9854a420c1ec8302817703c416e40a581020b72034c2a5088a188c22b83a305760ce421583af076202941ce806920ae01941f840a588ae0e8c15d8623088a0ce421583b1054a112c1818099014a0b6411d80f107e2182c03280bb06f6024c8418387020e0ae41f7842f10790b7618182d98142029401142bb8746111422582a507ca0d3416c82b985720afc15d82bd198e1bac35981110156024c0328e75063d0196327806485b30b641a683a308ae1114311842b06820cfc16e8fbf04320d0e0e8832d05ff1294251837685bb0e8c22b83eb0746188c22b844508560cfc152860b0056198c1d2834d05720aec1e98e8c85b30e8c1d880ed033d01a62218339073a12d416c905700d2008c0ff808d1fad04be1e0892304e20f0417f812f0c46112418187c701320b7425042ff825e248c22486470c420ae447983f911460c0c3e3809905fe0b7422d88c7037a0b541ce866d1d3104be09789230606026447987c708960fe4451834305ba231a1a1c30301320a94791846f083e0e641f782c310950b7615c82bd08620e3c1a9835d08c504be1f4869f05ba10fc8bf850901be03c40768023025e234c218849d1ba904be34f8ef509620ea421f862508aa10ac0488343060604240e888cd04ee04bc0b043e98d3e3bd42588923124e0c0c1b18bf88783112c30f8433057a0afc38a86f11e92223a1d1c8f307ee237a0dec3a303790bfe15f82bd0dd61e5c1f44271884209c448482ff0c42220c1e0842f20ea21fa210c90904e2188417f843b08421eec46b83c1086222dc887881705220ad437c86ef08ca068c1c3839511e206f444e4421a0ea18841e08435221e204c14884208877112431084788843112415a86f10df23b8c377864b08ca15241c38f0887b32b2c1bb427184e224221ddc60f07e909c61dd843b1246249c447848b11be09c448b86632046148429583d884e3112c217842104e203643e3448b89163bd2250cdff118d122e447848b122e11542f285db0bc221740ff813310e6098417e87c6893b0e3c3ea448b8cc6408c8358521009611ce2b084be86c7188c1b18302840f1114103443b85fe23ca1ddc3bb12110f8e32e86610ace19ba1e0c2bf057a112c39043bb889610ea17fc90907c6231c1f182ff088e11cc1c7843105720af41dd42ff888e11cc15c82bd0f6a10c417f83bb87820c0a17fc431071a1f04223842105fe18843d683bb0fa911ce239849d1212111c24544738f9e23344878431088e0e3c15c82bf05760af4250845f0e821d0c39487190d4e0d4c2fa809d10560a84084843f08e62392250c90f0862111c1c782b9057a0f0224ec433087222ea21ac3e511b210d445d43e5885e10c4458412f871a04bc48e43e387ca0f8a245c61f08410f8e1f1848b124511ce217844708e6188449684610e823b9c2118f53109d11ce21784728917111c21dc2bd057e187c21986eb0e8613d21f1c7bf089e243c15f82bb221e221c40d8293095e460c42186f11dce1ca408883e3015617d47a9843b073e15ac1bf43e587ca2422243c1ef04090f9644783e5088e443c24387c7104a245c1489183095e1bc4131884a890f0f94152846e87cb111c1528443057e0aec08480990f8e0e6417e846504be1d043a287290d3a0f9451d80ca890310bc1488f6488f310bc2104473888e1082237c92709ce245a21dc66b00750d361528445069a0c0a210c2bf057a1c821e0c09907820d4a192c353064a0f1220ac5e51e01) (ReplayFast.packedGroup 6 0xbac19644fd85d2042420c841707da0fac07980f901f613dc44f822303f2090427e45cb886610bc4d745018c2218247cb44c38986059215fc3af0ee9095e23286a10195094e013837682b3056488f825704a610cc2188557040e2f32129c159223e18ec12983a9087e070c77a82e91b5a177c04f821900461494763810104d618547aa84cf00de2754197425384ae2df415f8159223e095c22582530a020e3c5598bcd052612ba280c273016211ec56c42538c760d341818099013e172c1ca838f0a022e2c10c82528b970fbc56b42bf82b2447c12b82bf15020b8e1c78bca857f025c0ac863b223e095c22587410e963b9c34384670222037c05582bf0cd20adc12f85bb02020b8c10c83d285c7040410c82e3074a36d474c8eb5077a2f822ddc56b0843024c0cf42bf88a615642ee85e302962cc4833425782b2447c15085bb085a042404f80a30a4a14245a38159223e16ec150842d02120264218842f15260afc55387730842095c5d642bf82b2447c2dd8a930c4610c421782bf1ba2355437890d1164511f67738ee308f906de7738ee3036d0afe181809f0146149415f45958606027c051855b8a4a0fc20acc2a102b2156c21685cb221e155a2adc2a10bb205642ad458188960a3c06c848d178d156e2ad8b7c8adb0ebc7df455ba21e112c2ad8b0f028e2b5a2adc44b17962c3c5f0838f051e2a0406c874318061e242f88ff9180d05661508159085a172c0ac910f1b9d056615085d902b108be292819e82b3443c2c08159045e2bcc2528a82845f112414784af03571234557415987ae16040d58af3071e05642ad87410e962c34343859515be436415b41ab82f6160422483d7051e15b406c81ab179230040ac81e70e821d2c7738ee3144e1a1c23390ed054e0acc1178b40835716042f88449051e03640d58bc28be30c0c051853301ba410c1bb45d9887e172e0e18109013e1424292c0f10a4916f61cc8af0835711240ac81ab0e8115b6224828f095e156c1c7856c8b0341d42c085bb85423a9c2bb8419076203c42dcc109025b027c0964595854205ec15384bb0b2a19b483590230a7217ba2cac53301ba0ddc25985ee8b0b14cc2ca4581a21e2d1a242c453090a1d022abc42f0aad07ee0fd85048aef114c1f8819f0bea1094750863901561d042478387150115b60ec82330bae22b22adc44b0ece118c13987410e861d2c05787890d0e3b8c8768ee708ce262c5da83090b82126486c800a857f3b8c15f4559a0d60ddc299866c8aaf10c45d9454584c2175c134453583ce05ec22a82ab0ad212f4099860b22ad149607680228a030e1c1e98219065113f629a861489e326941c689b689cb08641964095812a03c47e0449f87420b72237c261126510ee08290c28843108c058875e87033c8c20f82c286bb14041c040cf819e2f9a090c3391ede048212cc35d06a9033e1f280cf16da0964210843b08de29a48c182630de111be15284e717e510ee4d98b6d0842096406783e5087611242ac8a6888770a942738ac50b0a29aa210d10f04b32db42b680cf16da11bc1f289b308420f944d982590c8e127c29985710ad6079c1bb8387071e0e5421d85b717060a3c274805315dd127e15185330b2a02640f38449126a118c14787410e8a1d2c34e868701960adc038825f21b2094c1028ada8843112424f843108422aa40cc84af051e2bba24fc49f071e2ee224fc44908c61d047739015158511be5b680cf08de0f944d9849f14ca2eec535820b889610c4148820a893f127c1c784e4893f127c272ca550b0a2aa224fc4310a8911be1f282ad17e5108621784311751095e0388252825b028c01140cf97ce2fb44d98257019e0f94222849f07322db43369023025a2fcc5348bab085e2f3c1618303083e0d941e7412d9366095c2108b6c825704ac09684dc84af033c24f83e50c4626cc887825717de2edc12a87411dc643b42378dd109e111be27e8b6a84af443c12b825988622ee212bc9b307ca127c0678b6d08de19b4811844b054a118c12b874b0d0e0c0c15b80a304be08b212bc9b308960f9406c8463051e1d043a58aff1dce1a1c04b8a9f021e0adc2fa80df04be139412c82a70606095c05181fb0045033e24f83e51366033c2bb81eb0ab60e6429285570cda408c7298361060515de4d983e508de15dc2a68ac08aef26cc237849f0a4a443c2abcbbb0ee62aa224fc9b3093e0e645f64535899e0cb224fc5570af2115c4d9853516da0f94152844b0ada127c04c90dd0156124a2b6c4211365157e0f786708aaf14d42ab8b6c8ab7299c2c28ac08aaf0f944d9844b0aae156614884af1585155e512854d84e20fba2a2c273090602c41488a248a6b0f9429a82ab054a188c0bd828b13663d4c2bc84e1093e079404c80ab018e1d8c34d45359366443c5dc8525886209cc0588ac28a47028c181451583fe0dea210ca69052210821d6c3ad1e45143e1cc8431013a145c28690e3081e0d5c1b6871e8a1b0db43a540cf96d62dbc1cc8a91019e141c3369022832b027428b819489fb2edc2928afc804f14e4294802688df443c23744f197de399459944e595b6436457f44e18496172c8ca44518a2e161a1f2c3e517e1074e2118ee70e82112c21881d2885712c4834441185c20f521f2cbe708660f940dc89b316da0a4c208844b0d6a0ad41c386f10856))) (q (q (ReplayFast.packedGroup 6 0x12fc27740278276360a00fc01f004d0afe07d83f1057e067a24ec0af015a127226ccf1b0c7e10f48454279829e0a2c0fec1fd02a209e2269c3a900be3efa261c623087a0722037c06f069d04f6312813c897f133c1f844b1882e3e9a099c4550265129e2538f4c879f03e4247433f875e1852022c045079d03d607a85a0864f114c1bf837d1bf60cfc2698f9c80bf017c1e8402d864e0cbc022802c82cb05942618d5d02d2386a213c4270b9a0a2a214c42920ad0ff61cc838f15590f6e1cc838f13f50f4e18e83111ac10f062118a9487770e342a743b18132421a18fc45520c50b168c38106847311040c841ff8ace0c4a00ac131002905f622a831e827336940608d50825342bc5389054822b10f419f804b07a1034675f8e791c3e3b046da86e91aed007619c837b1fae07fa002c2a10bb20074002806f81e60c02031c62502f61362002c01d00c61154150806f055a14d42b380d1022a00141df86011f7a12fc13f825f0c0a06d409c82251a760e1c232874b0d0e0adc4c841158b96112c1e9846081a3025411d406f803a018c0688115223e071c0be819f07e2106421283af0c1617e4040810103da01bc1a68027065a40441bb406f870e115433790d30252256c03741eda0ae0ca41e0832e82fb018c08a911f038e037c2788dd4822b034400e8455054207b40cf83f108320ec408a82c5073a05f41a6834700ca0c0c0e8809f077505f603180d1054200740f6819f07620fc408a82c5073a071c1c385f5084a1064312844b08c61d0c3c482eb04e602ac8338657051605f410c835b00de05144bf823912e50d6e15085b8858b067c1d783f10c4a123c7e0865703fe0a2c7c2835a83db018c14085cb12fe26444d689730a8a26f2068c01d00c6115411d84b101a2447c1d283db0c0a182c0f68445058a009c76d819087b7007488f83a508aa07b41628d2f06f507b688f8063047607b2068c063047603441c383a508ca0ff41e9c7430f121842068c063047612c400e910f07a6034423287430f1218441a683470606027c1ed40d1803a018c11d8455038e0fd406887948963018c06f82810b96065a237c4b108de24c2258c26704ca25a223fc0fb07e107b633783a507a63ad2031c01d08aa07b41408f11003a07b403183470606027c887834d05020fc41edd10f05020ab42228455054201940e883bb85fe3f041f683a507621392140c0f101da04b41814063803a07b415684450bf2447c078834d058a0a040318fc107e20e9415d832c86eb11541dd43478a523dfc1bb42c5888a0a84091857306ee009c03283528503115483b83850c0a182c19f8027032107b600e8455054207b421f81c30212027c2928f1083db007422a82c503da0d1c54985350502159c36e809503e21b8c1ba8b1f157d02561d08094850300740f682a1068e2a4c22a8567077e001413f82811f7a12fc30281b5027214bc112809f014634ec292838707da256c049437587f62f7c21a8ab8868f084c0f6c01d21a6443c549834708fe07b4139847b090602c41478a8483db19bc00e90d3221e2a4c1a3847f054212c412f83db0c122a4c1a3847f0cde0dd40f68da508f602c456a43db88aa0f6c2ef865e89630074869910f15260d1c23f84b08c1307b472944b195262afa1a3c1590896118c3a08ee708462a5a09bc399026d0b1600e82a1058a097c1a3853509622a4c30486dd0c0241f40588a8b04c22a0a304ca9300422a5a300c005077e3ef42efc27f113d12c6109834688ff0e641c78608868f177c00e42c5858a11fc1098add15260d1a23fc01d221e184a162c2c50a8e1654765866f1cfa007436e826c858b0074150911f1526180430980050ace0efc7de84bf04fe0a0430281b5027214bc11280990ba211fc69d84b1070e0e841348257058a2e8a309c2fd21a618241c786c08c132f1421a8aac8c03007415085df000a159c1df8fbd097e09fc1408605036a04e42978225013211fc69d84b1070e0e8412b82c51519177e33790d303da397a2cacae516f6175c5b2415987320e3c5ac401d82b200744df4577871a120a00ec01d0aee070c1d484450c4607241a0822e8aef0074887834d02b2071c2ac85950476177c30080f30aed180611d91c31d4e0fc41d780df0bde375417f91648bbf11142ee85f9001e03c47638081020217c42e3c26b0c2916560ac910f038e2fdc2fa85950039075622481d488eb086408042eb9312264c7fc896a803b443c00e847505d50436086869e803b007415082eb087e070c34f8ef50962042404f85250bbe3eb42e38ec720b604b22efc1c3054210fc084809f0a4a3bd431d85f90bbe0864763806f1caa0402175c159221e26fc30482eb137e1b4c30042eb937e037c17591b28c2313f44de460982b2443c30085f51d8e1dac2fc460195c63f0c06f85768bf30a8431d85b889fb25cc7fc89ac80d7424c7d68ef4803b02ac0ac910f15c6007403584758d3e070c086cfe31de901ae11d907c803b02ac150801d00d61a7c21f81c31dea04247d6809f0ab501ae0ac844b00d617d41f880df021a0bae4d686b30f1226f47fc897280d73a844df401d815619a48878159054213f404f80a30c76149410c802307e20404035826b05d61a7c77a801d238e133c197807f070e0dcc13942eb8896028c0e385f10c2a11d41758329070e1a222f8c471099e) (ReplayFast.packedGroup 6 0x140f5800d007a150c3378e6703c202c46d280110f020ba454983c30b2100f614e8005088a081c181809923020c9c225800507de071c23187430e8a1c6434183f5131e251c4c385170b721142006c29d019e18ec221918b0212028416c8525024601643378dc51b6201340678005001a0e1c1e189910b961b942f9823b1d8e020419784a706510036066809907de394c2e5835f04e6390c059803d01aa1a8c3e1800c82470a7422181090132112c002820706c20f0c4c883fd129a26ac14883b507260fa4283899913620c4c091837687fb0e1c2258005085e10a47b2829112a20e4c1fe4429853a110c084863b05b214b40528ec705760cba1fec44b000a3d9483e8291015612d44a443c3889644f41cc8ee70de22ddc8c18a7486c3081c14e844302120264225800507de0f0c1b083f5085e26b21fac6b50522254a1b0c455040e0a742218109131210bc13983390156419c2f6812306c20dda1aec0490152024431a4327870e114c193835c878719b43678238866f01ec54141638a5218dc0b1421d87f610a20ffc5d907f906b62e884dd078501ee03d81ad152e0a4c0ff8a29221e06ac4b141ff83fe2ae44b1910908f62abc1ca81bd154507fe234843307ee0fec5618aa3043a2b5c88481ff155d06b603d8a97159e258c1cc847a80f706b403d8ad5066e2b0c1fb8ab90b6600fc56b8d1115150cde54b8473040e2ae456b842f043b112c002821d1452047e5d586f101370e1c1fa407b835a01ec56a8ac3013610c421785db155e047c55c409b908e112c2be846120fa065c3a1805701c6039c38c87251516173401f8ad7157218845fb846b074e17f42fb8721011613ec2aa87650ede0cdc24584a10d32137405a83c3071e026c24c83548bb70a7c2d984e713b9143e2d9811e80f706b42878a99000a25945158291091a17cc2298ab100f6176a287c44b040e2a5c55c842f08c21d2c343821d800a17820d6c5ff035a2b3c56a80cf07f20fdc5518ab91cd200fc5578619151506b62ff8ad5159e033c54b821d12c62abc218850f032e28a40738a8b0606111414f826b207a023c0d682388c3310c41c685de843b258c0d1874b223e1a1c2f0419d885e0362047c26b03ea0a7c18189e1043a46dc047819c8bff2b545678207000a2a5c55c8963145210bc1cc8291090517868c18a288bbf039c6ea45db886610bc55d45cf885e17ca118c29f046116f61c785bc8b67198c39c445f96da0fe45a64429872a117a02ccdff2332016203dc39f1bfe01ec214453b87ee2bea08fc29f0b6501ee2b183390b32047c03d82df22851106220853b0471063e148818e8243110409091708b67179439c91710cd915064de89530a8226922b0c9bd12a612244d2448194f612045ef453985261862289c3f7176513e67588512855f112414984330dea0abc134874d09321bc427c8ee31a9217042ff82ee87a707cc14a86f307a61b847e343d38c3e1bc437986030f124682186c0eb23a1004e185830c801f004c00780f682e305c41e9816b02da35fa1e9cd5902de3a020b8cde91c0a05c469a430b86160f4c6b9430b86160c5c18c8d64861b0c346b844cf85063a2a266c5390bc20dda1d1c43d0bb618221a9c52520fd087e298866304f6139c1d182770ac2196c26785b28097198c13d821f009508e614f84cc834f0844581411d8c823c6c255811c802b0aac22a81a70cc215d42b7823900a614dc1a98014834f0a9422286050c16019400a81a70a6e08e20a1c2a5088a41140a14417a11637da08dc27b2186418c20b802a809709ec33183a3009614ac08d807c88e7198c23985ce8b9b09ec33185df1f7618342e6417f8cda19220b1c16302fe21b2108c211142919268118d9720d5190e8859182823704147cf41198232046c30145418a3a1cec36b878c822f0a6c08b432b810e099c36a832a89ff0e84001435d8c823c6c255854109fe0d720fdc17b054e07ea25bcd39018612da31fcda31a990c2612f83088c7b0a8403143fd87fa257231cc4331769177e331827b0bbe087e238821e82c7176c2f081628b9b181c082807d0b99087e2b0821e83030604011443b84f6198c21d852b1e3518be20b84bc877f0aa41df452986ee14e429481671f3e058a316c5d1131518a639f8b1882fb3ce40be866e844b014c11246278526376a263c38f098d18761538f8a84f3000413c4619852229fa309c663063d17661c6838f12c10b763cd82dc8b7315241ab833320cd163621885d88abb15242dc44f185220a4c52d441f8aba16321a7c41f21b904de09b84f085db0a7c1764135884a04d2122c245069d0dd6212837488ef0fdc23b40bb81da02ea2ccc6270b311616151858488370014067422d853e08b20c5c261031504d620d81348c130a8c29986448c030a442f945f9800a252a2e7c66304f60a7c2ef8053083218fc295807d03a2173a2c6c5630b190fd62298ee71dc6044408780ab01be0dfc3ca85490c9a0fd22efc29f00a61902289c5131769137616582c909b91636025858d06ed1766263873b0a3a103c70445cd853e178c31f45b98e86377c3a241438286011c18145a180820c0a2b9c45309863a1a13cc17b04f1153e213813c849f093c71c42459b1609141f8454582de37821ddc431077514be4dd838d135113be78f82be803f188c8118445003d0cfe19f83f089cb)) (q (ReplayFast.packedGroup 6 0x81c00d89e3008e2d94225848506d1011e2258b69132a10bc1b4907d06ce032200dc00904d603ec14e8033009a18ec00a844b040e097c15b8a130de21be4377846506d211f44d882fd01822f7400d8d7c802b0c0c155801508e600640f7806d00a6041c2bc8f53008e077430582c50fe9014e0f782ab02be06040ef82850306011c2ba8224809b0024019826b04be033c026805d01ee014c05e80bf962a2c6c217862917ed014e02982b70df21bbc23b8b2c80bb0d9c39c404d819e0c0c135825f009a01741fb855300a62cb202ec0cf00ba3d4c2fa8b1901ce078202ec25f019e111c0298a1314ca15e47a980ab03de2cf41bf836b233644d405f891480a72834882404d855616cc8d885e505da07bc1ea828503f201241b284ad0f02076a019c00901f609ac12f83fd009a00cc029805d163202f66888b7c80bb0adc3788ee7220a119c5a18305168100ce004804d07fa19a4019829d01f609ac6808dc700ba1a7c77a8ff7042a397c0e2811280bb185c1f283711d99013600483fd0cd200cc14e80fb04d6097c02e804d018607c405e80d1886610bc5ef40c388a603ec0cf8419075e13bc1f8833f02123d5418984bf0be2011c03f40bd817a26fc4a981d5230502f622580c3142607bc05585ba809b002412f826b00660ff402e86691a02114c068842d15262d9c2e5918b017a0bf48d1804c81a3112c334845908c241f44c880c99afa01dc0608e5f08523ad41d081ee80bb0f9407b805d086610bc12040c388960adc5098d510df203041dc406181ce3ba202ec44708c21d043a58ee70d0e44140b68b188067002407d826b04be003c78f823700660184029c50907c900ce225893f06e6278c02989c50522284c0198483015607bc09c40338ad6112c50980ab0841003e33484db0cdd00260198009001e0c0c1c581f9003641ac811821700fa03240a640539a5a283c1fb8d1113b5003e007803380a60024080811f00660c0c22280bb0cda07bc1c58239037609fc142805d22ad00ce14e81ef0185003e004810101be003c103801b04620d346aa830320d6408c1c585e30bba085c03e827f050a029c06881dd031216a48d68141030a00cc73c40d189a20cb40c28dd4801f047c14e80c3001e464413f81f903ee0d4406885e3014d047e14e81f5080a0c0a07bcd2d07ee344459640d1801e03dc8c88285032102de7fb842b044501b61e18f468013002414e80530cd2040403681ef018603c405b824f1e8e11c426a84d107063fdc09f8047065a462c08483a5142d02de080829d001201b40f780c301e2037c1b9844b127e02dc8c98130816f09fc142828702be02dc0ae83db0d61030e007919104fe07dc228406d8202014c3348009053a01b407880c30ad6114c06881bf029a059425482cf0b5e1fb2068c24f02ae3d1a064c4d1004f03240138d5c819303248de8dea819305ac09d8e068187040403680c305d2464c21f869f050e012429280910391030e0298009127e040403680f10cd20a740eb856b026209fc142828703f206fc0f280b702ba030c8cf85af0b463f4413780d105f613a40c240c381560dcc225811f1bf6415c1c383a1019227c419d80c2823f19a427b8615023e46b46b389f0837f114c0e58093037d075e029806d0cd20a742b5845302620a141b7827f0ad607740abc4d11eb62c042da413188a643bc44f87550b8a0faa036c10100a619a4004829d001e464413f828503ee114407b806d03220dec2cb859d226236444f8400983ea0a9c14e90ef0716464c8bb83070bd2042444f861d23a6075c004912a80a7055c1fe82ab06061114080838b050a07e40fb813100a607bc0c8847301ed114600780f723221944036873087fb136c86941918ca246920abc29d03ea101418190d303ea17348c983fc82633f6c029c5750ade04c40298157032110a63a58687085243445a644299472460c589423788960dcc230874b0d0e278c11b82b482db05b415b433ba1060cea1fec29d0716227c317810882db09942348b4082bf07bc6c7405b9cfe380c0b6815f1d8a016c71143f59c4e25fa1f3c42f08ee0e9c81543cf8c82169432241699c26353c0b48e60855f3d2415790d90de10b761c382dc8787135c1f842278556193c3028226825f0ce409742f5816e02e417a42c58306014a05ec45306720b12044cd39096e030c04480bc844f089c8ab40339c3e3ae400180331aed0e0e73185451aa106060c08d8e82bb462c0ae437b82ca1e140a642f586060bd41c5433f867e0fb2193c38d09f109065f18d11165d07ae3128457070507861f3819682ef114c7ad403982ee137c01c400d801a033a08fc241044500f608f9182801b078419b803d001a0c9c20d81eb086212942b041eb886212942258207069a0c0c8c081eb047611843a583618d0e460c4a9432783c20cdc01e800d0896106c193820705d213c404c84af0a810c9e225832709e212bc4d2432788960d341818099230207ac1b08327085e071c2c18a5286c308ec37183ee864f008430085f883d70e841e7832883c300f419b8b5b000a26442b28a44807b033c00680d50079048e5f083fb174903562299172807b18ec19c839f08a60a74221918b0212028416c837b0a4a158c2f683ed007a19441d785c6809b10cc2178bda807b0a74221918b021202842ad401187321642006c337019e) (ReplayFast.packedGroup 6 0x49c49f40bf817e1192091c4570b320ce4152858f0a2902fe1c38443137a25cc152821f136e0e4c204899f12fe43fc09786370239026e286809b017e08ec22591830de23b9c86784b4817f112c1b489ac8137033c23b89ac802b0a94273400b8012005421989f50136460c378847b03b211a477383950ba2119c0058ef5019e0c1409c400b8896460c3788ee7022202ac23386f90dde11a414884af017e0f5c0058122817f033c1828d2c813702fc02c8433089613f43c3878f0dde026a05fc43313ea112c06781310a1a02f605f84f4802b002400a80bd00b2002400a80bd0896460c3788ee7022202ac37c86ef052212bc0db8123827612d4091413b83460da45ee853d157902f622591830de23b9c08880ab08ce037c37c86ef1dc60a4425780cf220a02f409480c309da068c2328549070e0e5481c8f231546098c5cf412982520fe46038ad707022e92094c0ab034611941c38395018204a40de83ad180a19b40528d7c82532e845528ba716424714075812905b104e660181bd174902f68c186f90dde11dc3788ee7220a112c08880ab08ce037c37b86cb1dc60a4425780bd01863524276846515f62ae459685f50a92030412e8a0701ef0514093826702e502f623b8be0802b005402c82910d1a0024067850d002a112c1488ee71dc6119c08880df01ca038c05589bf0c42030c1fa8d4909da046423289bd12e603ac2fe85f7070e0c0c16c80990252258c05980f7017904a620082a50492053c094866d083e45c46fb825c82530a948118527031902fe05f8052802b110c00481310272460c3788ee71dc604ec4d789b10672114c1528129002904ee225842f01372a0404d89be82731d0423e89be82630a447db85cf1359002e2e4851b0522460c378861f0232076422585eb1dce044405784671dc612bc6a484ed055e17040054125844211da08fc0c3034504561fb860082271a7c1b2830281d703ac7a241098f2e1acc3a180c308c103de2a8812a81a30a3c20540c99dce3b8c061c3dd236502de133817880c3098403040838dc62d52033c3a9022a130a029c3f9133d00e61fc8b9e805b0e847e040158cda190478d84ab0ae500261008009001a00541fc8067005a111c1eb807b05d2026404180b70072014c21a8561133e02fe0de89b680a726440298042816f2dec2c189bc810729ec522843512a500560338201005a0024006844700f6020c2198431053a0ba404c80b7002a09ac81e8125017a264c36f83ef072a0e645a781bd16f1005600a8b7a816f25545238a5b095e0fbc1ca839914a206f453b4067805a46c4283800900f60ba404c8067086212944c883b512a5019e01682e9013246c4283800900f6019c1da899116b60fbc73483951699019e01682e90132002403d895314b20fbc2878066805b00b41008009001a111c1eb807b016e020c7db83f70aa610d45ef40b780662d9c2c185ca81070804004807b001a111c23080210e960d844c8402d84020024006844707ae01ec01680411f6e160c2a9402d853e0804004800d00f6020c13580b7085e00b4181903d013204945b280bda30642a40c7402d805a02de100800900f60034223846100421d2c34380b72306264205bc2010012003405b807a8107111c041842f14be02f44be8583162902f63218b648107111c0cb84610042020c073874b06da25e205bc3d7008200844a9408387ae0104010819701ce251203cc461148a014c4c8406d886629ea000c0012079019e53a839912a5017629c895701b229e202dc291089603642468bc2809b373c300404396ee2dec2f58990806710cc2178a60805b10bc52f401788aa12f418f85690b6e13ac113400f88fa2df2004c009001e005c8d885e5164a1a5a00bc009001e0a7c019830301fe101400b827f050a07e40fb8a8903de06241a885e3014e079403391af05b200b42d485b1204501060218a68802f168417a400f801e2644020800f0012013417480f901fe0e2c40c85e7002e07bc522844b0a12014e22f81bd16f6131c5ad404d8082003c004855316ce07c431d808304320ff4229810706822df41c281a106f9010e1fb8a5e8083003c4c8800f001201c402182e901fe0264020838b103207e42e885e7002e07bc12b80a7070e0e3c1ca804d16ba011c5a7404d889610cc23087430f120934522404788f23c8a021c00f16f6112c21984610e861e243a08ee70012011c00783fd148a09342e8804d0c7603fc023829d234e088c40e827f008601e40838471151228640f7856b03c901360679105017d011e14e803383ea09ac8d340178082005a007c009001e03e4284800f001203fc40c85d105d20e2c0fa80cf03b229ec00ac6431681003e0078009002a0f94068844b006629ec00dc2912306006c2414033889611ec14982b500371bc477384670222037c2714015853a0fdc52f8bdf221211ec8708639175e0e1c2838443201e03fc05b400f8012003c1f28015089611a4240400f853a002400d842d0646042407f838b01a220640fa8217001e016a00dc44b08b211840cb825f0e96039c8d3868703ea460c2348a3e802b03e42844009801209ac07d829d0066013431d8207002a006c02389e303e209ac1b380c2808f002413580fb053a00cc026863b002a112c07d825f142602ac15f84208037002413580fb053a00cc026863b002a)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc1058973088e0a44030897f009626da021c00b17720a440058447009a111c0218033002a0a44005800921a615a45798061164e2f24219860107f22e2420e81d90a0e174422b857107aa0b6c0e740438016033c0218447052201364d284af155d010e00a8a650016005406784470606006404c89a523061bc437b8ee70d3a119c08880df01562f0c1cc80cb00e23d4c2bc855f020100ce067800b00662a4c021860107ee44245ef4043952604545d74033819e00cc21882910aee0a940048445002a010c023c27b0cc641ac845802b1f79010e2f9803987ee2f62019c00b1772002c026801d87ee2eba00ac291001600242258015019e460c257848d0de21bdc37c8ee71dc61b2c37784670222441406f80ab003a032482a8d4908ca15242fa8af3155e2c9c060825d01ee27f200ec00b052212345e540158896002c00480cf0a1a26fc4d2843108c203244b986f1043624fa005c00b148a00e400e80d50072007400a80330016033c2238043037a011c24b8b4f086601e2023c4471326261421983f908c1010e067847700ba262200ec04300b2002c01c8043008e264422a80330c4a110c19c81eb075e01948c3839d03da0074050821880cb2d9c2258093043a026a023c039008600cc0058443054a0d8c05d899116ee0e6423281f107e201941894043806600e40058009019e111c23b8043008e125c049809b21fe3c9c097409b969617ac5a7409396ce08ac5b14047931e264c4c484571b820a641c3898521fe04bc0ad9196808700cc06784770072002c4c8804302460e1c1ce845f08c9010e5b185530345010622a80150c4a3bd434f8d2305c23eb419e8352806700cc8ba8038806700cc020803900161d04773844b227a112c3a08ee7152e15e4867917c80831d0477380390016033c2238033008244f402185eb21a60f02021d0d315310106019803900162ddc06787411dce111c89e87450d3a0e6454b844303d615e4181853f069d00e601c800b148900e601c8059007200240058041001e16545bd878702a900e6004800b0072010402180cf08ee01744c840438e82011c021406d89f61554368876c80871d0c3c487411dce2644225844315ce2dfc89e84331ff2093454d8b690ba20f441ea841107560b7c053839f08f10106004800b00722644021806d00b20102036c0cf08ee01765b281bd169a117c248404380721d0402180479dc641542a48ee704b5010e0058b7c80830a948b8853108860ce41cf80bd0caa0b5c8ac40398016112c021866d0066002c2258009204641ac01c8b770a6e141c221839908ca2df43b987710a9204e41eb855308be2a5c200839d008d00e60058b770066002c22587411dce44f43a286830cda408c29b850720d60a9400481430c46110c1cc85890b0e12e42a48b7d215e152c05680af02723b8c87685f51dce46cc06f90af01560f5c07186290bee2b944458a970256097424382d11bc100ce4c8800b801600cc01c80410896024c02e81bd002a01b202ec00b007201042258009013628dc33784af00ba3c7c515409b801600cc01c80410126112c004862b146a0a3c25782b50de23b9c0984093889600243a0874b1dce1a1c89e8457056a0a3c51b82c3066d010601c80330016026c2258041012606f4036ca4f072a01b42314093801228dc2258a7b00bb10cc06c8a748083002c01980390136112c02081bd027e0a3c25782b50de23b9c08880ab1452293c29e83951286033a020c62b001600cc01c809b0896002433690230226033c09d84af056a1bc47738ee308ce044488280df0252030c0d18a748067002c01c805d0126112c09f828f095e0ad437886f31dce1e24233811101be02ac01980a5017e0102049c4430e821d2c77386870896108c08880ab056a07ac14783370af2024a019c009146e00cc06c85fb146629dc7fc8a5c80bb00e4005809b0896047c019805d14fa118423186b905ba010208fc0090016026c09d803908960a9408f82b50de23b9c08880ab0242114c067847714bd04fe0048a34823f002409d84430cda0ad4811906b0de214dc08f413b851e28d208fc0091dce3b8c08f8139819e02f619c857280bb112c0198461001228dc257811101560ad437886f31dc61e2402e81390c3e046405e82331ff2298a05ec009145e0cdc23b80bc827329fc51580c3017b14f4067405d8896002451b803301b212bc02e8a77017a207c119411f88ee297408f8a62817b112c0048a33033a28ba04dc74b0d0e002c0049111146900e64a9800b8522112c005809b230612bc37886f91dce1bbc08880ab017a04c421989f509ea07642e88ef521fe033c2fd80388263112c08880ab00b217ec067813907f204c422b812305860e745514139834611941c3812321a62b4205ec44b0136460c3788ee7022202ac37c86ef052212bc0058443027210cc4fa84f508f602f41ca80cf096a17ec5cf41398896026c8c186f11dce0444055846701be1be43778291095e002c22180a5017a033c2fd80bf0263434c56a40bf88860a941f88065084102f61fb83f917262ae40f5839d0af240e2052c44303460da423283870bf62adc2bc903903d5026e04d80590136002c2258009019e1434052843313ea02f2052c0cf017e014c8c189bd12e60eb487f80a50de6102418185d10daa1b844bf809905b203bc080825f0e56) (ReplayFast.packedGroup 6 0xa8c06c4037889600dc038833712c2116c4ae403780ca26cc225800f00e2259c3d3896512c225740ff8621000e0a8c871843104e62a7c3b387410e8617dc2fe854b1dce032439291b301ca038c1ef8721066a02d434a848b09421444166803d013200dc1e28de512bd01c6043844b001e023c4d4896d00e2268a047c0651366112c218808f077625c414785f301921bc410d893c811f003c4bb852f0a3d021e0078995131e261c1dd8958801f023c04384db011e002488f800f066e03440828435012a03440828293011e002420d844712fe039c7748265127d04160078337020a023c004841b010e074c2118ee70e8211dc5e485b3175d041604a89bd011e0024002841b010e16cc0898fb7153a25fa068c08f0012447c0078337017f02fc4c84095811e0efc043408f811e001c043800500170a84005863c811f003c19b8007012a023c04380d10426074c21a8af4812b0ab4043c095010e0ff404a8009010e18941558e2b0c7a001414d8523020e024a04ac1050186003c5848007054a02546f28099010e0194047863d054a033c223805d012602ac509846f0732124a04ac0870c7a0a9403280cf001e025429d806520fa02ac049cf530af2024a082d0d3010d023e0078ae4810f003c19b8087000e023c082911f12e610d45864105800e106c08286db0141041619b800708361d043a58ee70d0e13147a489bc811f001c8878087001e023c2188bc3066e001c151844b020a044c0588a1304be126c6e7411388622692082c431089625b404a80b10732124c06cc0991bc9023e003841b0142003c19b87411dce001c20d84c501a21d04773841b220a1314047897e81a3003c4b940878186001c04380a516f6034400783371b7e2642043c08701b103de23b83a707ee0f1a068c98f152a05642c8403980ca033c23b846313120e3c5a9400f8186003c01c8087000e0ab403280cf088e0a3c068843100c2017459340d1826e15ea043c0070896106c156910f16ee2d6c87187411dce441402e8b188073030c03280cf001e03dc00382ad136e04dc01c80d1010d036606c82ad000d03de03280cf1b9e003c2be80a10e961a1c88880d880c73d4c303860d0af20a941a3806303f6059c12981050126041c25980a303610366032813716b626442a9800703a6034454b40d58ba20de41aa40d1854a018c7a98579012602ac1d883028187443c0034065800a001a02fcf1f1daa19ba007c007000a003c150863d21a6002e155856900f2002c7a9400f8186003c0038005019e049414b80d1221e10fc02f84350355017e100812501a201942048387026e25fc4e582a9051a109402f40d1957210d44d640c3800e264454b910f017f074c5ad400f800e2dec1478005019e111c4de80611682003c218910f1791003e15484af15aa18f406c8c010af2025c0078078814b443c36f40a1888e04dc231409b8836001a04ac431085e2bb2049c00b0469021e2a68ace80f3079c3c9404b8192081412f804a80e30a3c1f4406b96ee116c5bd404d854614cc33184d900990196219857a80bb0a8c21e81630239016e1fb83e680b310e4193401f8542007a007c14f001d002e74e800a809b198c08d4047830e001a006c201001900d621f806a802b114c04a400f83ce07f2005c28509c1001e00a8a45089601342188059071e118c3a2869d098e00240058015001e001c01a8b7b0286011a02cc015132100d61db843108962644572813716ee027423185170e861d1401e86d50d3a021c0c980c7019602bc01a4007809a10c400783b7002a00244c88ae50896131c2308b7b0e8a050c34e800716ee011e4c8805b169a0a244f140078862112c23087450d061d0c36a838f013a145c043803d0326162412b8315000e065a021c3a506fd003e00a800b001e2d6c22581f10aa62d1c0048991071e12942638463152e2dec3a087431dc61b5438c80430c26127c5be4043854a1114572829516b60e3c04e8553168e05fc5bb82ab0a2e06541ab81750666132c2a7400f802a01340078991013a0e3c2c68b7a801f010c00a800b168e002402c844b08c21d04023800e80b30024021804d002a002c0bf8455168e264409b8b770896027423185170aba06ca021c04d002a002c5a3844b08c21d0c3c4873b16f60054005804d0012050c021805b00b1011e1528445008d016e4c88ae5071e278c09384fe80b300240058015009a0a943118b4702fe112c23087450d3a1d0c36a87411dce033c4c88ae5026e2ddc882809d094a0a5428b819516322a5c0d980c702ea0aa42a480ab1ea6092c0f24043869a033c4c88ae516ca2d3402c809d00860f9c1068dee80b32d941638b4c809b00540058b5a807b0e3412c90e2802b002c00a8a5908960054218803d01a2118c1c78952807b005409f401b81921a3200ac03d089610c400d8014809711241ac404388620e2416383fb00861d0c22e840f081a0c92021c7190e4a104a01ec015007a460c3788ee708ce037c284403d8012002c01e8af323062ebc379804305e62f22021c5d7179100f600a800b0c4600f434f835d060500f600a800b0086373c0048291007a2f2c22a827b0cc6408c835852b056a17bc0e886f10b8a3b9c0d2403d889600f2021c00b1b9e016c4d24033815202442b94015802a010c1058489137900560218431006600541488009019e)) (q (ReplayFast.packedGroup 6 0x133400e4005800210c40078bca8003004400d8005013600046888b27008e2d02008c01b000a026c00080110e3234443108447164e0e3c12a8767153e09cc3a084c10bee02bc0568ee7019246cc07183df0e2a13ec034803680370014000809b1a222c62002c007001200fc04d800100221c646888447000a009459e839907c6006c54f876704e6118c2fe85f70a9602bc05687411dce46cc0718b41006f026c003800f0ab22c9c4378adf0bca00dc5964025800a000409b8009054e026c22380070ece2a7c13984630a9217d405587410e963b9c34391b3056e037c12f803c803f007c0044005813600046888007000a009459e83990c522a7a01bc4dd04e2035402d40258002026c223800902b2118c54f87410bea3b9c8d980df004a00dc572403d812e010c1868474806f0024003800102b205ec153809b088e118c3a091c9029e00dc0358b5a806f11140fd835a80030024003809b001e00dc000803d007e012c88280e71dce3754378838f21a22802025c00f168a2ca4023c293091900fe150803e807b000404d800f007a039c1718dd4807b002400382a10b0a027c06e84450c1212cc01e800f168500f60bd82a70976029c01e4001806e026c22380530002012c02b805901ce065c6ea83f707320e3c0234059801e2d145948627167d000602980370012001c150800f00b201946e8826b000101965858af7222e2c4202cc00f0b01014e01b809b000e0024007801f0096015c0e6805280af003c2de85df15c1014e04d8009003e012c0038005001e19b46969023032e039c59f8ae105fa148c12f822d0605012e223800f051e162c0308b3e807f025c2b5803d83ce05ec15384bb00f2054413c80fd035d00de0078b7c803f001c0bd800f054e0074238866d003d0076222817b05420a9c0fd84bb0a0a0d6c0a5814f017208d2006c01d006e026c2238009000e00340618991134a25cc4de8d110526376c4bf89b70073079c08b4037803a00240dc800d13221f0c11989bc803b0074311800f000e026c887800d006e1d0401c81cd12e500e63c181c721ad00de0048ee307ea37444b9401d8402002401b80c3001a003c3369023003a01940678447054a00240038de5035226444db89a51a220a3c21890e312fe012c3a0401d803a08040048037854a111400380218a660b04304401d801a0804222800f0cda41ac81184ab003a106c4d980bd02fd00768358201211626b423b87411dc6001c004817b003e0a9c1fa401b8892162a008c44b0211002600d809b000e0044004910f003a074c0108b5b21f22f22010c1d3001e2f3421a8b5e803b0a846f2809f15c600346888991137a25fc149848301d617cc041812d0192086407786f106120402004c00900370cdc0618963152e0a3c0d540098022002400d81d30896001c0618199017e051c579401b8022002400682a5000e030c6f284cd03320e8c089800708363444061897f017e25cc0da80eb051e17cc096848300a602041c380da80230024008801b003a084c003401d80ca0f94010857d066e2a4c00e8037154e20ec5478abb071e438431c898b0ece2a7c28c850b0ba613041774037866e00f41fb812500d22a62010c06507ca2a4c225842303a6008477383f70de21d045d88f4900710076549800f003a0cdc56c81251579007600781d30a26008200dc00700220024109801d00ca0f942e58037131226bc149801b0be500de00382a100ca0f9468886210b96112c23b83a707ee1d0c390907d032e2fdc23587250f12022c27d805701c617f42fb803700b211a44d387cb007e260202cc98712f21ebc01fc1ad141500de2e582eb08d217cc1478974803b01941f285cb001e26c44e08007024a11dc1fb82a112ee1d0c0cb878901ce260c505862d132900460618065019e11142258009000e18242e880110c4200dc00e833713ba2ae4557884707ee0e9c02d80f7071e41f454f846b0e420b2416580d30bfa17dc27d849d094500760e980b1003a373c83e403780ca071c7db907d032e2fdc2358963134a26b43e1805701c617f42fb8551016601d2008c065001e155c696800d00422b5a006c00f137d002601b800900f60034008803f03a62f0c79784231dce1d0423b8bd8808f00240078bc71e5e2f7201fc9b7002300dc03d803f0ee636fc0618010807f01ec00680090896011c02c8d1107763fd43cd86ef1e5e002401f8ae3014100fe01f841512f50166023800d0012112c007805913823cbc00789a91bb60a4c04340598012003c01f8415130626a429780e702c1011e006807b0896011c1dd8ff50f361bbc23b89a100b226bc1f18988808f003400789b108ee1d2c343804700b227047a4899480b300240078440808f003c00683f7089626a402389c100b2021a023c00f001a10bc1fb819701ce260c13580090536003c222903d22ba08e201ec621089610bc1fb83a717ee41f423587210bfa02b40364037818600dc01e8047155e019403880ce80eb137402d407184aa1d040648337152e01a6218844b0929011e0078ab315a610c419b844b001e162c54d403d80ca003c21181d301621acc35c87890f3600f431584331b7e0f942c88bc715e222fc7509055052e011c2fb85fd0aa218c431985d500d201d201ec1d300221dcc5e1401188461adc34e80b103a6003c5e68bc700220e640038557018e) (ReplayFast.packedGroup 6 0x50c01740078002006c001c03f00060bfc00580cf000e167c1bb801901f2007c34f807307e1007e2f783af0b86366200cc00305fe0a9400580cf0032007c15c8de50202012405d82e6803f006400180070016033c34f803a8033000c003800b019e13a400c81010176019c1a64019800e000c2d58328800f00340f7800b019e19b422a8003000e0bfc15d84e51b7a02ec1a640078016033c336845500060bfc00382ab20e1001e00580cf00060bfc00c869f000e38a200cc0f909c9001e0008c991c5e04046d580df01e60ef45958af916c2062c55a4003807e008c00185a1088a188c00580cf00320ae41d480070219006600f86630046000c18180f90b42003400580cf0d3e00a42cd85b10b4e0d447e2908b010a295c0f48019046a12c47d5833e803f008c00185a10016033c336801f05720d8c08640299c5e38c4714831100a5008e001830301f216841528445001a002c067808100720c841f88023011a123a011c0a900460b541d980288073000c07c8039007e002c06780550b3616c47e0405780021b8436a896f129e040c49d405580160bdc029c0011c5e38c47148dab0dfa0ef47874039807e0c0c15284450016033c3368455003e0fb478883af0051007e00681ef003d000e000800d02860a94222800b019e000c1d48de50d3e040402480f3017614948e7810d012204f4336832f0b6200be6ec8d431c6205bc01c40038002002c0678003000b473c07981008007002c0678003069a02ec0804003801a050c00580cf065a00bc33180530b4e16c402a8057000a000a02bc0011692266c5ce84c915410156009830b1cf60c547374053801a0cb40a18089007900be006814303de00040178345007901360008a30809700fc0214047850638da021c1e91c6d00fe00081a6800700045268ae913da2e14093817100060d246f1403d80022d245268ae9016e27b201dc59f05fe0ddc84584f28073000450a401f800238c46d58e290b7e38ba00ec001028201fc4f64011886e09a2006c001003e00e433480110016033c04b800d003a00fc8e7803b0506151c1368e8a80770ea40e1822e8073007c008800b019e14d4869401f801a0004008817b0542007c008800b019e0a040bd82a10556132c213819e803f0b4c2ac81e70a6646ea008c00d003e00741098001159200040068011001202c40d380378002054c5fe40118002003400f801d0016033c36e8567002a00248e7801104da000415080b1056e284c37886f3080e3b9c37087890216037c01b8de50506151c0e08e8b1c6e2c1459c85a7051e07cc107403780020adc37b869d0de61e2404c80a30d0a031428482e50506151c0e08e73061e2e6a00fd10f006e002c0678281001a0a8400f85590ba2002400082d30a66473c00880b1056e054c50986f10de62c1c59d86e1051e07cc107809904da00ec15b401f800200241568037239e002c0678281001a00e407f8303013214241a68347003e00f45558bbd170a02c41cb8684807b000401e8ac88073000400482ad006e473c00580cf050200341818099007100f65fa80b107221a1201cc001056e1bdc34e803915562b1c1c88910806f002c06782810a12000401b85590016033c1408623069a0d1c01e80ff060635bc12280a3013e03d401183f10a0208fc17f832d1a5601544f6403d800200dc222800d05a60d2c00580cf05020c0c051809f01ea008c0cf865122f6108201dc0010de21bdc23e869d159a00e605883cb018900de00580cf0502111431184550c1e0dd48c38ec706b5007e1a183f0803b000415e400b804a00040058b02801f0a5c1e982b0801700040058009003e0a5c01c400b8002003c00e800b04ea002400f82970c5600ec10880370cd2038415886f1142a2ff45eb812701923ee470140378c56017a005c001003a002400f862b006e0a0c5df800b221229ba005c00101d6003c15382a103ce002c6f28bfd025a053c37d403b800229ba01bc0010012007c14b82111fd210e45df401d8002007400f40218a3a02746ca400b801e0f5c005401f8002007c01b8021239e035c59b4021800200840a182a5089a191c0078009001a0b4c537803b1bca026400082110002436c37986d50dc22854093832b079a1caa01dc3d700020844000856b21b61bc437b8ee70d96044408780ab01be2854093803b02e6051412e81df082e0d4201dc001018201dc00183a1173100de0008bfa80430004150800f0c8e111401082d31369007e0008d27001a007c5fe8037001200041478039889e018459b403780022fec0a180090002003c152844508762fd4000800f1ea6113c14782a5088a10ec01d82ab07ae3bac15a80ab0de2024c104828b05fe05d400085791ea60a3c10881ef03c6091c71a8e31193237642bf86030406414a00fc00117fa007c0078001239e18f415083d7012602ac00482b70de23b9c88a401f801e007c01f90d2803f003c1eb804d00ba018a007c00f003e009600080e91369007e0008b02803b18ac337801b807626d2007c00f00230004564400f80120a3c22784af001b00044da400980022dca003c339201100162b581768003001c887800d0012026c0028d11000210c45934009801a001400084310012001c0bd82a7001e00440f38039144e1bc48888af2802300042198431003e2f22007c009000e003400080a5168e))) (q (q (ReplayFast.packedGroup 5 0x3ec12f800d0016033c003866f0cd2115400980150a8e0a0c00885ab0b2616b4099800f1a9e396c18c8e4e8023000400980070cd2000c07f80fb04be00342a382830022006c007801d003e360418b8d74803f0c7418c8eb6803b35ec761831b1d65003e000800f1691006e33785a50b62006c010839f00020a0c2a3801f003a39846a7831d1cb500861af83f280370004141854700360e7c00f80890039007e0008a43131a2dd40108b568037026400083870506002451b82b30de61bdc3c4869d0c22006c00ec001001f29345748b9b001e2c72009c00b019e000c07d80070cde19a42b3802c8023002c067822902fa01bc0f48e611b5e370c70981691bf9001e001800b019e001c07d8508800f0014336800301f6002c067800705fe167c00f8376800f0004002866d00060c0c152844501fe001c1bb83cf159600441988b98800f001400183030132003407f825f0ba2001c15c866d0012013415986f30dee1b54370869d0026015c00883870b62006e31f89010195004e0008a4d15d2040c4f640079efe422c00180ff000e013c196401180260c2c0088d73061e3a6a008c31b0335001e001800b08fe033a002c00301f6002c067830104d9000e01f8007000a03e4001800b019e004400bcef50d3e3eb41f840118002006a003c0010006002c0678669000e0f648e74007800619a433780050016033c0038011087e0ea40228041021900460008003050600045b98bfb00222f5a003c00b019e000c3348455000a03e400682f7000e005601a8fe0800f000433486470cde15f42a382831cfa010c0dc85691d1211b42018768800b000400580cf000a000400580cf001a000c0038019002e00542a3827d07c1005e00080171cfe35741218e84802f00042be8e7f002e006e2a384ce802f000474282f7076e1a7c1ff8fb10e66009c11e40159dea133a003c0010006002c067861b0cde19a400a80070b2616b400b8ef5008d005e22a854704fa1a7c1e4866104ee04d200ac0030cd219bc00580cf020203cc003859f0b56164c2d684e9002e0052003c00100160034001866f0cd204040678455000e3bd41418e7d1ab63a0c0258db3037212f40a482511c31001e00580cf0006151c21f84d2800700fc00383030b42000c835902309560034222800b019e00641cd80328033000400d40078006001c00c801d031238e200ed06b0016033c811830305e21a7c845810101da03cc28180f1001a050c1528623005216a400e81c51e5500a6006814305f200f2011c02b20fe15ca00cc0032046001c29082a5088a002c067801909d201f4015856c8033000c8118007003216a41974019801a) (ReplayFast.packedGroup 2 0xc07d8011001e151c13e91be80230004003800301fe097c00780110026151c1418ed11b0e3b2c18e800915d22e3c0708b9a8027003c00180fb0016005c0674011800603fc197800707420062007c00301f6002c0678509000e41ac81184ab00060a9422280fb0016033c8458f7f0045001e000800301fe)) (q (ReplayFast.packedGroup 1 0x140088ef5050636ec6e58d87001228dc15986f30f1218441368a371a36097c15986f102320144066803104524254355848b015a00da008c00b019e) (ReplayFast.packedGroup 0 0x128001001a002c067800304be03ec07f8007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28822 : (runProg 6 (evenMask 217) (s28822,get4 s28822 0) p28822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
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
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4306 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R Z5389 u84 84),Z1307,Z1307⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5869 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3018,(R Z7546 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z176 76),(R Z4530 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1490 93),(R Z5516 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R Z6292 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3333,Z7718,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4695 u112 112),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1823,(R Z5643 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2713 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3633⟩,⟨⟨(R u93 Z1082 93),(R Z4847 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2027 103),Z5754,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2843,Z6871,Z2843,Z2843⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4356,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1356 u74 74),(R Z5417 u84 84),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7612 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z282 78),Z4576,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5546 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2532 49),(R Z6464 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,Z7761,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4722 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1857,Z5671,Z1857,Z1857⟩,⟨Z2762,(R Z6719 u24 24),Z2762,Z2762⟩,Z3689⟩,⟨⟨Z1132,(R Z4869 u72 72),Z1132,Z1132⟩,⟨(R u103 Z2062 103),Z5785,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2878,(R Z7110 u24 24),Z2878,Z2878⟩,(R (R Z3986 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4402 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1391,(R Z5458 u96 96),Z1391,Z1391⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,(R Z7646 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z360,Z4606,Z360,Z360⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5573,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R Z7817 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4797 u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5705 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,(R Z6817 u64 64),Z2783,Z2783⟩,Z3758⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z4903 u72 72),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2156,(R Z5810 u112 112),Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R (R Z7336 u24 24) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6216 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R Z7675 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4664 u60 60) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1756,Z5597,Z1756,Z1756⟩,⟨Z2651,(R Z6584 u99 99),Z2651,Z2651⟩,Z3564⟩,⟨⟨Z992,(R Z4822 u72 72),Z992,Z992⟩,⟨Z1966,(R (R Z5733 u96 96) u112 112),Z1966,Z1966⟩,⟨Z2818,Z6840,Z2818,Z2818⟩,Z3813⟩,⟨⟨Z1198,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1198,Z1198⟩,⟨Z2209,(R (R Z5851 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2989,(R (R Z7511 u24 24) u64 64),Z2989,Z2989⟩,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4316,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1322,(R Z5401 u84 84),Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z5956,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3041,Z7559,Z3041,Z3041⟩⟩,⟨⟨(R u1 Z195 1),(R Z4538 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),(R Z5527 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,Z7727,Z3341,Z3341⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1828,(R (R Z5647 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2736,Z6668,Z2736,Z2736⟩,Z3642⟩,⟨⟨Z1102,(R (R Z4852 u72 72) u96 96),Z1102,Z1102⟩,⟨Z2041,(R (R Z5758 u60 60) u124 124),Z2041,Z2041⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6889 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,(R (R Z5428 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7633 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z4584,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1592 93),Z5553,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6476 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,(R (R Z7775 u64 64) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z898,(R (R Z4728 u60 60) u124 124),Z898,Z898⟩,⟨(R (R Z1866 u99 99) u108 108),Z5679,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2769,Z6793,Z2769,Z2769⟩,Z3716⟩,⟨⟨Z1137,(R Z4875 u72 72),Z1137,Z1137⟩,⟨(R u109 Z2110 109),Z5796,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,(R Z7207 u74 74),Z2882,Z2882⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4410 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1396,Z5464,Z1396,Z1396⟩,⟨(R u45 Z2385 45),(R Z6136 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7654 u24 24) u99 99),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4612 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1729,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2590 49),(R Z6536 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R (R Z7826 u64 64) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z959,(R Z4803 u72 72),Z959,Z959⟩,⟨Z1936,(R (R Z5712 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2787,(R Z6821 u24 24),Z2787,Z2787⟩,Z3763⟩,⟨⟨Z1179,(R Z5330 u84 84),Z1179,Z1179⟩,⟨Z2170,(R (R Z5814 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z7390,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4490,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5496 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2490 49),(R (R Z6232 u64 64) u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7684 u24 24) u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4670,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1762,(R Z5612 u112 112),Z1762,Z1762⟩,⟨Z2660,(R (R Z6600 u64 64) u99 99),Z2660,Z2660⟩,Z3589⟩,⟨⟨Z999,(R Z4826 u72 72),Z999,Z999⟩,⟨Z1972,(R Z5737 u96 96),Z1972,Z1972⟩,⟨Z2822,(R Z6848 u99 99),Z2822,Z2822⟩,Z3822⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5375 u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2234,(R Z5855 u112 112),Z2234,Z2234⟩,⟨(R Z2993 u124 124),Z7517,(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1330,(R Z5406 u84 84),Z1330,Z1330⟩,⟨(R u45 Z2304 45),(R Z5984 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,(R Z7572 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1502 29),(R Z5536 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R Z7735 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R Z4704 u112 112),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1832,Z5652,Z1832,Z1832⟩,⟨Z2746,Z6684,Z2746,Z2746⟩,Z3649⟩,⟨⟨(R Z1117 u24 24),(R (R (R (R Z4856 u60 60) u72 72) u96 96) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2046,Z5770,Z2046,Z2046⟩,⟨Z2870,(R (R Z6981 u24 24) u64 64),Z2870,Z2870⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4370,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1374,(R Z5438 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),(R Z7637 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z308 15),Z4595,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5557,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,(R Z7789 u99 99),Z3460,Z3460⟩⟩,⟨⟨Z906,(R (R Z4786 u72 72) u84 84),Z906,Z906⟩,⟨(R Z1870 u108 108),(R Z5693 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2774,(R Z6799 u108 108),Z2774,Z2774⟩,Z3729⟩,⟨⟨Z1144,(R Z4888 u72 72),Z1144,Z1144⟩,⟨(R u109 Z2122 109),Z5800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2886,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2886,Z2886⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4416,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6184 u74 74),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3244,(R Z7665 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4618,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3525,(R Z7841 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z980,(R Z4809 u72 72),Z980,Z980⟩,⟨Z1943,(R Z5716 u96 96),Z1943,Z1943⟩,⟨Z2802,(R (R Z6828 u24 24) u64 64),Z2802,Z2802⟩,Z3769⟩,⟨⟨Z1183,(R Z5342 u84 84),Z1183,Z1183⟩,⟨(R (R Z2185 u74 74) u108 108),Z5841,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2946,Z7493,Z2946,Z2946⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4502 u60 60) u124 124),Z141,Z141⟩,⟨(R u29 Z1472 29),(R Z5501 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z7691,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z547 76),Z4679,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1788 u39 39),Z5621,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2677 u84 84),Z6616,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3614⟩,⟨⟨Z1009,(R Z4834 u72 72),Z1009,Z1009⟩,⟨(R u103 Z2011 103),(R (R Z5743 u96 96) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2829 103),(R Z6856 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3826⟩,⟨⟨Z1254,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1254,Z1254⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5860 u60 60) u124 124),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z2997,(R Z7531 u99 99),Z2997,Z2997⟩,(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4350 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,(R (R Z5411 u84 84) u112 112),Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z6000,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z7585,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u29 Z1509 29),(R Z5540 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),(R Z6451 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3390,(R Z7747 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4712 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1836,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1836,Z1836⟩,⟨Z2751,(R Z6700 u64 64),Z2751,Z2751⟩,Z3672⟩,⟨⟨Z1122,(R Z4861 u72 72),Z1122,Z1122⟩,⟨Z2050,(R (R (R Z5780 u60 60) u112 112) u124 124),Z2050,Z2050⟩,⟨Z2874,Z7087,Z2874,Z2874⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1382 u31 31),Z5444,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3196,(R (R Z7642 u24 24) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u103 Z345 103),(R Z4602 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5569 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6508 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,(R Z7807 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z927,(R (R Z4792 u72 72) u84 84),Z927,Z927⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5700 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2778,(R Z6806 u24 24),Z2778,Z2778⟩,Z3735⟩,⟨⟨Z1148,(R Z4899 u72 72),Z1148,Z1148⟩,⟨Z2145,(R (R Z5804 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2890,(R (R Z7286 u64 64) u74 74),Z2890,Z2890⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4450 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1410,(R (R Z5478 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2440,(R (R Z6200 u74 74) u99 99),Z2440,Z2440⟩,⟨Z3258,(R (R Z7669 u24 24) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4655 u112 112),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R Z2626 u99 99),(R Z6568 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3536,(R Z7848 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4815 u72 72) u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1950,(R Z5721 u96 96),Z1950,Z1950⟩,⟨(R Z2812 u39 39),Z6834,(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3794⟩,⟨⟨Z1193,(R Z5353 u84 84),Z1193,Z1193⟩,⟨Z2197,(R (R Z5847 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z7501 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4510,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1485 93),Z5505,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,(R Z7711 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4687,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1819,(R Z5633 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z6632 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩,⟨⟨Z1065,(R (R Z4838 u72 72) u96 96),Z1065,Z1065⟩,⟨(R u103 Z2023 103),(R Z5748 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),(R Z6863 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3843⟩,⟨⟨(R u93 Z1287 93),(R (R Z5385 u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,(R Z5865 u112 112),Z2247,Z2247⟩,⟨Z3012,Z7542,Z3012,Z3012⟩,(R Z4300 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4308 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1316,(R Z5397 u84 84),Z1316,Z1316⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5870 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),(R (R Z7551 u64 64) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4531 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1492 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6400 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4696 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1825,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z6656,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3635⟩,⟨⟨(R u93 Z1083 93),(R Z4848 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5755,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2846,(R Z6873 u64 64),Z2846,Z2846⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4358 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1357 u74 74),Z5421,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7617 u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4579 u60 60) u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1535 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),(R (R Z6467 u24 24) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R Z7762 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4723 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1860,Z5673,Z1860,Z1860⟩,⟨Z2763,(R Z6736 u24 24),Z2763,Z2763⟩,Z3690⟩,⟨⟨Z1133,(R Z4872 u72 72),Z1133,Z1133⟩,⟨Z2068,(R (R Z5786 u60 60) u124 124),Z2068,Z2068⟩,⟨Z2879,(R (R Z7111 u24 24) u108 108),Z2879,Z2879⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4403 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,(R (R Z5459 u96 96) u112 112),Z1393,Z1393⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6120,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3208,(R (R Z7651 u24 24) u64 64),Z3208,Z3208⟩⟩,⟨⟨Z366,Z4608,Z366,Z366⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R Z7820 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z934,(R (R Z4798 u72 72) u84 84),Z934,Z934⟩,⟨(R u109 Z1917 109),(R (R Z5706 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2784,(R Z6818 u24 24),Z2784,Z2784⟩,Z3759⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R Z5317 u84 84),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2157,(R (R Z5811 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u113 Z2921 113),(R Z7340 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R (R Z4037 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4466,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1415,Z5493,Z1415,Z1415⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6220 u74 74),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3292,(R (R Z7677 u24 24) u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u15 Z525 15),Z4666,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1759,(R (R Z5603 u96 96) u112 112),Z1759,Z1759⟩,⟨(R Z2652 u60 60),(R Z6588 u99 99),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3572⟩,⟨⟨Z993,(R (R (R Z4823 u60 60) u72 72) u124 124),Z993,Z993⟩,⟨Z1968,(R Z5734 u96 96),Z1968,Z1968⟩,⟨(R u103 Z2819 103),(R Z6841 u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3818⟩,⟨⟨Z1199,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z1199,Z1199⟩,⟨Z2210,Z5852,Z2210,Z2210⟩,⟨Z2990,Z7512,Z2990,Z2990⟩,(R Z4276 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4322,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1323,(R Z5402 u84 84),Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3042,(R Z7567 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4541 u60 60) u96 96) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5529 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2519 113),(R Z6416 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R Z4700 u60 60) u112 112) u124 124),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1829,Z5649,Z1829,Z1829⟩,⟨Z2742,(R Z6672 u64 64),Z2742,Z2742⟩,Z3644⟩,⟨⟨Z1105,(R (R Z4853 u72 72) u96 96),Z1105,Z1105⟩,⟨Z2043,Z5760,Z2043,Z2043⟩,⟨Z2867,Z6951,Z2867,Z2867⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4363,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,Z5429,Z1368,Z1368⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6036 u74 74),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3158,(R (R Z7634 u24 24) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u93 Z1594 93),(R Z5554 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z6480 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,(R (R Z7776 u99 99) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z900,Z4730,Z900,Z900⟩,⟨(R Z1867 u99 99),(R Z5688 u112 112),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2771,(R Z6794 u24 24),Z2771,Z2771⟩,Z3719⟩,⟨⟨Z1138,(R Z4885 u72 72),Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R Z5797 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2883,(R (R Z7227 u24 24) u74 74),Z2883,Z2883⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4411 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6152,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7660 u24 24) u108 108),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4614,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1730,(R Z5579 u112 112),Z1730,Z1730⟩,⟨(R u49 Z2591 49),Z6540,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,(R (R Z7831 u64 64) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z960,(R Z4804 u72 72),Z960,Z960⟩,⟨Z1937,(R Z5713 u96 96),Z1937,Z1937⟩,⟨Z2789,(R (R Z6822 u24 24) u108 108),Z2789,Z2789⟩,Z3764⟩,⟨⟨Z1180,(R (R Z5335 u84 84) u112 112),Z1180,Z1180⟩,⟨Z2179,(R (R Z5815 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u113 Z2934 113),(R Z7396 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4041 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4494 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1442 76),Z5498,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2493 49),Z6244,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7686 u24 24) u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u76 Z541 76),Z4672,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1763,(R (R Z5614 u60 60) u124 124),Z1763,Z1763⟩,⟨Z2666,(R Z6604 u108 108),Z2666,Z2666⟩,Z3591⟩,⟨⟨Z1003,(R (R Z4827 u72 72) u96 96),Z1003,Z1003⟩,⟨Z1974,(R Z5739 u96 96),Z1974,Z1974⟩,⟨(R u103 Z2823 103),(R (R Z6849 u99 99) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3823⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z5376 u84 84),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5856 u112 112),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R Z2994 u124 124),(R Z7521 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4343,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1335,(R (R Z5408 u84 84) u112 112),Z1335,Z1335⟩,⟨(R u45 Z2306 45),Z5988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3046 u124 124),(R Z7575 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4546 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1504 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R (R Z7740 u64 64) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z830,(R Z4706 u112 112),Z830,Z830⟩,⟨Z1833,(R Z5653 u96 96),Z1833,Z1833⟩,⟨Z2748,(R Z6688 u64 64),Z2748,Z2748⟩,Z3651⟩,⟨⟨(R Z1118 u24 24),(R (R Z4857 u72 72) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2047,(R (R Z5771 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2871,(R Z7015 u64 64),Z2871,Z2871⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4378 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,Z5439,Z1376,Z1376⟩,⟨(R u45 Z2332 45),Z6064,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z7638 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z314 15),Z4596,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5558,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z7800 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z907,(R (R Z4787 u72 72) u84 84),Z907,Z907⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨Z2775,Z6800,Z2775,Z2775⟩,Z3730⟩,⟨⟨Z1145,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1145,Z1145⟩,⟨(R u109 Z2128 109),Z5801,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,(R Z7245 u74 74),Z2887,Z2887⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,Z5474,Z1407,Z1407⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6188 u24 24) u74 74),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3246,(R (R Z7666 u24 24) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z469,Z4619,Z469,Z469⟩,⟨Z1736,Z5583,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,Z7844,Z3527,Z3527⟩⟩,⟨⟨Z981,(R (R (R Z4810 u60 60) u72 72) u124 124),Z981,Z981⟩,⟨Z1946,(R Z5718 u96 96),Z1946,Z1946⟩,⟨(R Z2808 u39 39),Z6829,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3773⟩,⟨⟨Z1184,(R Z5345 u84 84),Z1184,Z1184⟩,⟨(R Z2187 u74 74),Z5842,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2953,(R Z7494 u108 108),Z2953,Z2953⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨Z147,(R (R Z4503 u60 60) u124 124),Z147,Z147⟩,⟨(R u29 Z1477 29),(R Z5502 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z6260 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4683 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1789,(R (R Z5622 u60 60) u124 124),Z1789,Z1789⟩,⟨(R (R Z2678 u84 84) u124 124),Z6620,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3615⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2012 103),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2830 103),Z6857,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3827⟩,⟨⟨(R u29 Z1255 29),(R Z5380 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5861 u60 60) u124 124),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z2998 u124 124),(R Z7539 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4294 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4351 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1348,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R Z6004 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),(R Z7587 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z260,Z4566,Z260,Z260⟩,⟨(R u93 Z1531 93),(R Z5541 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z6452 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3392,(R Z7748 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4714,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5662 u96 96),Z1837,Z1837⟩,⟨Z2752,(R Z6707 u64 64),Z2752,Z2752⟩,Z3674⟩,⟨⟨Z1124,(R (R Z4863 u72 72) u112 112),Z1124,Z1124⟩,⟨(R Z2053 u39 39),(R Z5781 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2875,Z7099,Z2875,Z2875⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4393,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1383 u31 31),(R Z5449 u112 112),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2360 109),Z6084,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3198,(R (R Z7643 u24 24) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4603 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6512,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3467,Z7810,Z3467,Z3467⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1905 109),(R Z5701 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6807,Z2780,Z2780⟩,Z3739⟩,⟨⟨Z1160,(R Z4900 u72 72),Z1160,Z1160⟩,⟨Z2150,Z5806,Z2150,Z2150⟩,⟨Z2891,(R (R Z7291 u64 64) u74 74),Z2891,Z2891⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4458 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨Z2446,(R Z6204 u74 74),Z2446,Z2446⟩,⟨Z3259,(R (R Z7670 u24 24) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z483 u12 12),Z4660,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1752,Z5592,Z1752,Z1752⟩,⟨Z2628,(R Z6572 u99 99),Z2628,Z2628⟩,Z3538⟩,⟨⟨(R Z986 u84 84),(R Z4816 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1957,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1957,Z1957⟩,⟨Z2815,Z6836,Z2815,Z2815⟩,Z3799⟩,⟨⟨Z1195,(R Z5356 u84 84),Z1195,Z1195⟩,⟨Z2198,Z5848,Z2198,Z2198⟩,⟨Z2978,(R Z7504 u24 24),Z2978,Z2978⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4516 u96 96),Z164,Z164⟩,⟨(R u93 Z1486 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R Z7712 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4690,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1820,(R (R Z5635 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2693 49),(R Z6636 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3619⟩,⟨⟨(R u93 Z1070 93),(R Z4840 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2835,(R Z6866 u108 108),Z2835,Z2835⟩,Z3852⟩,⟨⟨(R u93 Z1292 93),(R Z5386 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2253,Z2253⟩,⟨Z3015,Z7543,Z3015,Z3015⟩,(R (R (R Z4301 u60 60) u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4310 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1317,(R Z5399 u84 84),Z1317,Z1317⟩,⟨(R (R Z2268 u12 12) u60 60),Z5871,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3037,Z7552,Z3037,Z3037⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4534 u96 96) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6404 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3337,(R Z7722 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z4697 u60 60) u112 112) u124 124),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1826,(R Z5645 u112 112),Z1826,Z1826⟩,⟨Z2731,Z6660,Z2731,Z2731⟩,Z3637⟩,⟨⟨Z1091,(R (R Z4849 u72 72) u96 96),Z1091,Z1091⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5756 u112 112),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2852,Z6876,Z2852,Z2852⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4359 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1358 u74 74),Z5425,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4580 u60 60) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5550,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2550 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,(R (R Z7769 u99 99) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z883,(R (R Z4724 u60 60) u124 124),Z883,Z883⟩,⟨Z1863,(R Z5675 u112 112),Z1863,Z1863⟩,⟨Z2764,(R (R Z6752 u24 24) u74 74),Z2764,Z2764⟩,Z3708⟩,⟨⟨Z1134,(R (R (R Z4873 u60 60) u72 72) u124 124),Z1134,Z1134⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5787 u60 60) u124 124),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2880,(R (R Z7117 u24 24) u64 64),Z2880,Z2880⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4406,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1394,Z1394⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6128,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3209,(R (R Z7652 u24 24) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4610 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6532 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,(R (R Z7822 u64 64) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z936,(R Z4801 u72 72),Z936,Z936⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z2785,(R Z6819 u24 24),Z2785,Z2785⟩,Z3761⟩,⟨⟨Z1175,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1175,Z1175⟩,⟨Z2158,Z5812,Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4470 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1418,(R Z5494 u112 112),Z1418,Z1418⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6224 u74 74),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7680 u24 24),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4667,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1760,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1760,Z1760⟩,⟨(R Z2653 u60 60),(R Z6592 u99 99),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3575⟩,⟨⟨Z997,(R Z4824 u72 72),Z997,Z997⟩,⟨Z1969,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1969,Z1969⟩,⟨Z2820,Z6842,Z2820,Z2820⟩,Z3820⟩,⟨⟨Z1200,(R (R Z5371 u84 84) u96 96),Z1200,Z1200⟩,⟨Z2211,(R Z5853 u112 112),Z2211,Z2211⟩,⟨Z2991,Z7514,Z2991,Z2991⟩,(R Z4277 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4326 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,(R (R Z5403 u84 84) u112 112),Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R Z5964 u74 74),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3043,(R Z7570 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,(R Z5532 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6420,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z7733 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4702 u112 112),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1830,(R (R Z5650 u60 60) u124 124),Z1830,Z1830⟩,⟨Z2743,Z6676,Z2743,Z2743⟩,Z3645⟩,⟨⟨Z1114,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1114,Z1114⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨Z2868,(R Z6971 u24 24),Z2868,Z2868⟩,Z3877⟩⟩,⟨⟨⟨Z35,Z4366,Z35,Z35⟩,⟨Z1369,Z5434,Z1369,Z1369⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R Z7635 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z302 15),Z4593,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5555,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2554 113),(R Z6484 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,(R (R (R Z7781 u64 64) u99 99) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z901,Z4731,Z901,Z901⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5690 u60 60) u124 124),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2772,Z6795,Z2772,Z2772⟩,Z3724⟩,⟨⟨Z1140,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2116 109),Z5798,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2884,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2884,Z2884⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨Z88,Z4414,Z88,Z88⟩,⟨Z1403,(R Z5468 u112 112),Z1403,Z1403⟩,⟨(R u45 Z2394 45),(R Z6168 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3237 u31 31),(R Z7661 u24 24),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u1 Z408 1),Z4615,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1731,(R Z5580 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R Z6544 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3519,(R (R Z7832 u64 64) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z962,(R Z4806 u72 72),Z962,Z962⟩,⟨Z1940,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1940,Z1940⟩,⟨Z2792,(R Z6823 u24 24),Z2792,Z2792⟩,Z3765⟩,⟨⟨Z1181,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1181,Z1181⟩,⟨(R Z2183 u108 108),Z5816,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7489 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4496 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5499 u112 112),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2495 49),(R Z6248 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7688 u99 99),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4674 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1786 u39 39),Z5618,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2675 u124 124),Z6608,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3594⟩,⟨⟨Z1004,(R Z4829 u72 72),Z1004,Z1004⟩,⟨Z1975,(R (R (R Z5740 u60 60) u96 96) u124 124),Z1975,Z1975⟩,⟨(R u103 Z2827 103),(R Z6850 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3824⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z5377 u84 84) u112 112),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5857 u60 60) u124 124),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z2995 u124 124),Z7523,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4289 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1337,(R (R (R (R Z5409 u60 60) u84 84) u112 112) u124 124),Z1337,Z1337⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5992,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3047 u124 124),(R (R Z7577 u24 24) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4550 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1505 29),(R Z5538 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,(R Z7741 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1834,(R Z5656 u96 96),Z1834,Z1834⟩,⟨Z2749,Z6692,Z2749,Z2749⟩,Z3663⟩,⟨⟨(R Z1119 u24 24),(R (R Z4858 u72 72) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2048,Z5772,Z2048,Z2048⟩,⟨Z2872,Z7028,Z2872,Z2872⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4385,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,(R (R Z5440 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2334 45),(R Z6068 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,(R Z7639 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R Z323 u39 39),Z4598,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z5567 u112 112),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6500 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,(R (R Z7802 u64 64) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z908,(R (R Z4789 u72 72) u84 84),Z908,Z908⟩,⟨(R u45 Z1880 45),(R Z5698 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2776,Z6801,Z2776,Z2776⟩,Z3732⟩,⟨⟨Z1146,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z1146,Z1146⟩,⟨Z2133,(R Z5802 u112 112),Z2133,Z2133⟩,⟨Z2888,(R (R Z7271 u64 64) u74 74),Z2888,Z2888⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4426 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1408,Z5475,Z1408,Z1408⟩,⟨(R u109 Z2420 109),(R Z6192 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3254,(R (R Z7667 u24 24) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4620,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1749,(R (R Z5584 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,Z7846,Z3528,Z3528⟩⟩,⟨⟨(R Z983 u84 84),(R Z4811 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1947,(R Z5719 u96 96),Z1947,Z1947⟩,⟨(R Z2810 u39 39),(R Z6830 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3774⟩,⟨⟨Z1186,(R (R Z5347 u84 84) u112 112),Z1186,Z1186⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5843 u112 112),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2964,Z7495,Z2964,Z2964⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨Z153,(R (R Z4504 u60 60) u124 124),Z153,Z153⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R Z5503 u60 60) u124 124),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2508 113),(R Z6268 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z554,(R (R Z4684 u60 60) u124 124),Z554,Z554⟩,⟨(R Z1791 u39 39),Z5623,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6624,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3616⟩,⟨⟨Z1042,(R Z4836 u72 72),Z1042,Z1042⟩,⟨(R u103 Z2013 103),(R (R Z5745 u96 96) u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2831,Z6860,Z2831,Z2831⟩,Z3829⟩,⟨⟨(R u93 Z1281 93),(R Z5381 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u99 99),(R (R (R Z5863 u60 60) u112 112) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2999,Z7540,Z2999,Z2999⟩,(R (R Z4296 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4352 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1354 u74 74),(R (R (R Z5415 u60 60) u84 84) u124 124),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u109 Z2316 109),Z6008,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R Z7597 u99 99),Z3051,Z3051⟩⟩,⟨⟨Z263,Z4567,Z263,Z263⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5542,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2529 49),(R Z6456 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R (R Z7753 u64 64) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4715,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,(R Z5667 u112 112),Z1838,Z1838⟩,⟨Z2754,(R Z6708 u64 64),Z2754,Z2754⟩,Z3675⟩,⟨⟨Z1127,(R Z4864 u72 72),Z1127,Z1127⟩,⟨(R u103 Z2057 103),(R Z5782 u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2876,(R Z7106 u64 64),Z2876,Z2876⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,(R (R Z5451 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2361 109),Z6092,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,(R Z7644 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z354,(R Z4604 u112 112),Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,(R Z7811 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4795 u72 72) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5702 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,(R Z6811 u108 108),Z2781,Z2781⟩,Z3741⟩,⟨⟨Z1161,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1161,Z1161⟩,⟨Z2151,(R Z5807 u112 112),Z2151,Z2151⟩,⟨Z2892,Z7312,Z2892,Z2892⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4459 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1412,Z5490,Z1412,Z1412⟩,⟨(R Z2456 u64 64),(R (R Z6208 u74 74) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3260,(R (R Z7671 u24 24) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4662 u60 60) u124 124),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1753,(R Z5593 u112 112),Z1753,Z1753⟩,⟨Z2647,(R (R Z6576 u99 99) u108 108),Z2647,Z2647⟩,Z3540⟩,⟨⟨Z988,(R Z4817 u72 72),Z988,Z988⟩,⟨Z1962,(R Z5723 u96 96),Z1962,Z1962⟩,⟨(R u103 Z2816 103),(R Z6838 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3800⟩,⟨⟨Z1196,(R (R Z5358 u84 84) u112 112),Z1196,Z1196⟩,⟨Z2199,Z5849,Z2199,Z2199⟩,⟨Z2979,(R (R Z7505 u24 24) u108 108),Z2979,Z2979⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4518 u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7715 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z599 76),(R Z4693 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1821,Z5639,Z1821,Z1821⟩,⟨(R u49 Z2694 49),(R Z6640 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3620⟩,⟨⟨(R u93 Z1076 93),(R Z4842 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2840,(R (R Z6868 u64 64) u108 108),Z2840,Z2840⟩,Z3854⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2263 u60 60),(R (R (R Z5867 u60 60) u112 112) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3016,Z7544,Z3016,Z3016⟩,(R (R (R Z4303 u60 60) u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4312 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1321,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1321,Z1321⟩,⟨(R u45 Z2297 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R Z7556 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z194,(R (R Z4535 u96 96) u112 112),Z194,Z194⟩,⟨(R u93 Z1495 93),Z5522,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,Z7725,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1827,(R Z5646 u112 112),Z1827,Z1827⟩,⟨Z2734,Z6664,Z2734,Z2734⟩,Z3641⟩,⟨⟨Z1095,(R (R Z4850 u72 72) u96 96),Z1095,Z1095⟩,⟨Z2030,Z5757,Z2030,Z2030⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6882 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4360 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1359 u74 74),(R Z5426 u112 112),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7625,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u78 Z293 78),Z4582,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1590 93),Z5552,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6472 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3415,(R Z7770 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z894,(R (R Z4727 u60 60) u124 124),Z894,Z894⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5677 u60 60) u124 124),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2768,(R Z6778 u64 64),Z2768,Z2768⟩,Z3710⟩,⟨⟨Z1135,(R Z4874 u72 72),Z1135,Z1135⟩,⟨(R u45 Z2084 45),Z5788,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2881,Z7165,Z2881,Z2881⟩,(R Z3993 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4409 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,(R Z5462 u96 96),Z1395,Z1395⟩,⟨(R u45 Z2383 45),Z6132,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,(R (R (R Z7653 u24 24) u99 99) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4611 u60 60) u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1723,(R Z5577 u112 112),Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z6535 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R Z7825 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z941,(R (R Z4802 u72 72) u96 96),Z941,Z941⟩,⟨Z1930,(R Z5708 u96 96),Z1930,Z1930⟩,⟨Z2786,(R (R Z6820 u24 24) u99 99),Z2786,Z2786⟩,Z3762⟩,⟨⟨Z1177,(R Z5325 u84 84),Z1177,Z1177⟩,⟨Z2159,Z5813,Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4478,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1424,Z5495,Z1424,Z1424⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6228 u74 74),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7681 u24 24) u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4668,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1761,(R Z5607 u96 96),Z1761,Z1761⟩,⟨(R Z2654 u60 60),(R Z6596 u99 99),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3581⟩,⟨⟨Z998,(R Z4825 u72 72),Z998,Z998⟩,⟨Z1971,(R Z5736 u96 96),Z1971,Z1971⟩,⟨(R u103 Z2821 103),(R Z6847 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3821⟩,⟨⟨Z1231,(R Z5373 u84 84),Z1231,Z1231⟩,⟨Z2212,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2212,Z2212⟩,⟨Z2992,Z7516,Z2992,Z2992⟩,(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1329,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1329,Z1329⟩,⟨(R u45 Z2303 45),Z5980,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R (R Z7571 u24 24) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1501 29),(R Z5535 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z6424 u108 108),Z2522,Z2522⟩,⟨Z3357,(R (R Z7734 u99 99) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),(R Z4703 u112 112),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31)⟩,⟨Z1831,(R (R Z5651 u60 60) u124 124),Z1831,Z1831⟩,⟨Z2745,Z6680,Z2745,Z2745⟩,Z3647⟩,⟨⟨(R Z1116 u24 24),(R (R Z4855 u72 72) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2045,(R Z5769 u112 112),Z2045,Z2045⟩,⟨Z2869,(R Z6974 u24 24),Z2869,Z2869⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4368,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z6056 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3180 u64 64),(R (R Z7636 u24 24) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z305 15),Z4594,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z5556 u60 60) u124 124),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2555 113),(R Z6488 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3430,(R (R Z7786 u64 64) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨(R (R Z1869 u99 99) u108 108),Z5691,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2773,Z6798,Z2773,Z2773⟩,Z3726⟩,⟨⟨Z1143,(R Z4887 u72 72),Z1143,Z1143⟩,⟨(R u109 Z2121 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,(R (R Z7235 u24 24) u74 74),Z2885,Z2885⟩,(R (R Z4005 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4415,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1404,(R (R Z5470 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6172 u74 74),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3242,(R Z7664 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z447 65),Z4616,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1734,(R (R Z5581 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,Z7835,Z3521,Z3521⟩⟩,⟨⟨Z979,(R (R Z4808 u72 72) u112 112),Z979,Z979⟩,⟨Z1941,(R Z5715 u96 96),Z1941,Z1941⟩,⟨Z2796,(R Z6826 u24 24),Z2796,Z2796⟩,Z3767⟩,⟨⟨Z1182,(R Z5338 u84 84),Z1182,Z1182⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z5840 u60 60) u124 124),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2942,Z7490,Z2942,Z2942⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4501 u60 60) u124 124),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u29 Z1470 29),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z6252,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7690 u108 108),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4677,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1787 u39 39),Z5619,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6612,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3613⟩,⟨⟨Z1005,(R (R Z4833 u72 72) u112 112),Z1005,Z1005⟩,⟨(R u103 Z2007 103),(R Z5742 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2828,(R (R Z6855 u64 64) u99 99),Z2828,Z2828⟩,Z3825⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z5378 u84 84),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2238 u108 108),Z5859,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7524 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4290 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4347,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,(R (R Z5410 u84 84) u112 112),Z1342,Z1342⟩,⟨(R u109 Z2313 109),(R Z5996 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z7582,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4552 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1507 29),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),(R Z6448 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,Z7742,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4711 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1835,(R (R Z5658 u96 96) u112 112),Z1835,Z1835⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,Z3668⟩,⟨⟨(R Z1121 u24 24),(R Z4859 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2049,(R (R Z5776 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2873,Z7029,Z2873,Z2873⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4386,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1381 u31 31),Z5441,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2335 45),Z6072,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7640 u24 24),Z3195,Z3195⟩⟩,⟨⟨(R u103 Z342 103),Z4599,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5568,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2575,Z6504,Z2575,Z2575⟩,⟨Z3464,Z7805,Z3464,Z3464⟩⟩,⟨⟨Z926,(R (R Z4790 u72 72) u84 84),Z926,Z926⟩,⟨(R Z1894 u39 39),(R (R (R Z5699 u60 60) u112 112) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2777,(R Z6805 u64 64),Z2777,Z2777⟩,Z3733⟩,⟨⟨Z1147,(R (R (R Z4898 u60 60) u72 72) u124 124),Z1147,Z1147⟩,⟨Z2136,Z5803,Z2136,Z2136⟩,⟨Z2889,(R Z7285 u74 74),Z2889,Z2889⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4434,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1409,(R Z5476 u112 112),Z1409,Z1409⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6196 u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3255,(R (R Z7668 u24 24) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4651,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1750,(R (R Z5585 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R Z7847 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z984 u84 84),(R Z4812 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1948,(R (R Z5720 u96 96) u112 112),Z1948,Z1948⟩,⟨(R Z2811 u39 39),Z6833,(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3793⟩,⟨⟨Z1187,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1187,Z1187⟩,⟨Z2189,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2189,Z2189⟩,⟨Z2965,(R Z7500 u64 64),Z2965,Z2965⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨Z160,Z4506,Z160,Z160⟩,⟨(R u93 Z1484 93),Z5504,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z6272,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7699 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u79 79),Z4686,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6628 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3617⟩,⟨⟨(R u29 Z1044 29),(R Z4837 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2019 103),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R Z6862 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3830⟩,⟨⟨(R u93 Z1286 93),(R Z5383 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,(R Z5864 u112 112),Z2243,Z2243⟩,⟨Z3011,Z7541,Z3011,Z3011⟩,(R Z4298 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1355,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7611 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4572 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1533 93),Z5545,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R (R Z6460 u24 24) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3397,(R Z7758 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R (R Z5669 u60 60) u124 124),Z1856,Z1856⟩,⟨Z2757,(R Z6712 u64 64),Z2757,Z2757⟩,Z3679⟩,⟨⟨Z1131,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1131,Z1131⟩,⟨(R u103 Z2059 103),(R (R Z5783 u60 60) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2877,(R Z7107 u24 24),Z2877,Z2877⟩,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4397,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6100 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3206,(R (R Z7645 u24 24) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z357,Z4605,Z357,Z357⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5572 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,(R Z7816 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5704,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,Z6812,Z2782,Z2782⟩,Z3756⟩,⟨⟨Z1167,(R (R (R Z4902 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨Z2152,(R (R (R Z5808 u60 60) u112 112) u124 124),Z2152,Z2152⟩,⟨Z2893,(R Z7335 u24 24),Z2893,Z2893⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4460 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1413,(R (R Z5491 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2457 u16 16),(R Z6212 u74 74),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3261,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z512,(R (R Z4663 u60 60) u124 124),Z512,Z512⟩,⟨Z1755,(R (R Z5595 u60 60) u124 124),Z1755,Z1755⟩,⟨(R Z2649 u60 60),(R Z6580 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3542⟩,⟨⟨Z991,(R Z4819 u72 72),Z991,Z991⟩,⟨Z1963,(R Z5724 u96 96),Z1963,Z1963⟩,⟨Z2817,(R Z6839 u99 99),Z2817,Z2817⟩,Z3811⟩,⟨⟨Z1197,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1197,Z1197⟩,⟨Z2205,(R (R Z5850 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2982,(R Z7506 u24 24),Z2982,Z2982⟩,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4527 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1489 93),Z5508,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R (R Z7717 u64 64) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4694 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1822,Z5642,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6644 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5752 u96 96),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2841,Z6869,Z2841,Z2841⟩,Z3857⟩,⟨⟨Z1304,(R Z5388 u84 84),Z1304,Z1304⟩,⟨(R Z2264 u12 12),(R Z5868 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3017,(R Z7545 u64 64),Z3017,Z3017⟩,(R (R (R Z4304 u60 60) u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28822 ok28822)
