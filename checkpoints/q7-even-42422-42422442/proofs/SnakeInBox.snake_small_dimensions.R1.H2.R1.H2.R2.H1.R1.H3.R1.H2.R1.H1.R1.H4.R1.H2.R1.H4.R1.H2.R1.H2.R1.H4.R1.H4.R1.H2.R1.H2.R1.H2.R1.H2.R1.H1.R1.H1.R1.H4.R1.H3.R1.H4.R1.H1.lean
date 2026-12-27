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
private def s36119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 7305658340891777351716) (lf 57349)) (node (lf 828746454143238280) (lf 131952334995500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 7379508364282998194206) (lf 1564857) (lf 1564857)) (node (lf 2056413) (lf 134154915373144) (lf 2056413) (lf 2056413))) (node (node (lf 13745036271623) (lf 3195205) (lf 8560226106682844512324) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 711647908914774032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 1080963973643681836) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 8560181037701221892104) (lf 1990851) (lf 1990851))) (node (node (lf 9961448974183116652550) (lf 3424633) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7717953587) (lf 8855139800492854706200) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 738675560167014408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 118756785979406) (lf 7584194637) (lf 7584194637))) (node (node (lf 702645114753925252) (lf 1080947480969371672) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076626847213796245654) (lf 810733698323644444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186922480205844) (lf 16846258284) (lf 186922480205844) (lf 186922480205844)) (node (lf 16443654372) (lf 129753378816036) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 1335443) (lf 3440925) (lf 1098987171735978020) (lf 1335443)) (node (lf 121506572181645) (lf 918844280247222339) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 8855401012569777553438) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911))) (node (node (lf 110511187435657) (lf 3457357) (lf 8560226107782356140102) (lf 110511187435657)) (node (lf 3154485291) (lf 1008885487810969616) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 7527091332868290822190) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 1099008060578168840) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 11363464596172608782372) (lf 1008889885857480728) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1071978770662473870) (lf 140747891343368) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211047) (lf 17181081620) (lf 7584211047) (lf 7584211047))) (node (node (lf 87421443301523) (lf 918820090991370268) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 7379481341585722294300) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 972867689868099620) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 118759604551736) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 9076626837863919976486) (lf 11074084997)) (node (lf 303139) (lf 1080976068271767619) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1080962874132037672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556818520) (lf 114358336749576) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1155085) (lf 3440987) (lf 1153040265822011472) (lf 1155085)) (node (lf 61026049810471) (lf 8855220860888101011472) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 8855256909476329340980) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940559) (lf 819744752043212816) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 8855220865286147522584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 738675560972320788) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792662171752) (lf 8707908119275567382548) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 7527172387765978988572) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 140754334040102) (lf 6510288983) (lf 6510288983)) (node (lf 25502253116) (lf 118760544075846) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 1153035866164822072) (lf 4764852231)) (node (lf 125355399856260) (lf 7526956208386795044880) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874311) (lf 810743593928343596) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 8560036922513145774088) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 3309929) (lf 140753864687704) (lf 112710479126669)) (node (lf 16040583343) (lf 7896125277042280857616) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323595) (lf 8855355989767643299894) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 8707691942095406694412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946329107) (lf 711652308504789016) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 8265060162915189489688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353737) (lf 11141341222) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 6789140491931134230550) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 48932092846089) (lf 100066497314856) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548469) (lf 1008893184392364062) (lf 1548469) (lf 1548469)) (node (lf 123709622509721) (lf 1130533261996294212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 135254426697816) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1153012775078117412) (lf 1106053)) (node (lf 972878684850651272) (lf 918829992434565166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17248526521) (lf 7379517371482252951582) (lf 17248526521) (lf 17248526521)) (node (lf 2056415) (lf 138005085749352) (lf 2056415) (lf 2056415))) (node (node (lf 40133852274697) (lf 3162439) (lf 1153035866970128452) (lf 40133852274697)) (node (lf 31338833174537) (lf 7379409277394614468624) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 963882476215304236) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 12282405043) (lf 6641539518842936737816) (lf 12282405043) (lf 12282405043)) (node (lf 16040730823) (lf 828747552714588168) (lf 16040730823) (lf 16040730823)) (node (lf 59930162339885) (lf 7969732108252646506510) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 810733705035423876) (lf 878288799225069596) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813353) (lf 963856087935942684) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 16509747227) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 17181212708) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 872488965) (lf 3359007) (lf 8781623046772594769956) (lf 872488965)) (node (lf 990895282651873420) (lf 963880284506996808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 112713432342661) (lf 112155286667304) (lf 112713432342661) (lf 112713432342661)) (node (lf 778327) (lf 81372987424776) (lf 778327) (lf 778327))) (node (node (lf 900803497552822404) (lf 3244369) (lf 8707836089169320017990) (lf 900803497552822404)) (node (lf 15771984011) (lf 819734300642869264) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 7527172397661583638574) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 81373255860236) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 684626312694005776) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 819738698689380376) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 882790748511567884) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503521126143666995246) (lf 1098979474080727060) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985504407) (lf 1008913529384468508) (lf 100615985504407) (lf 100615985504407)) (node (lf 499763) (lf 8855220867485170778140) (lf 499763) (lf 499763)) (node (lf 135804653068439) (lf 134151424737307) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986683961) (lf 16376070200) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221601413) (lf 3408169) (lf 1153035864956862502) (lf 13221601413)) (node (lf 1351843) (lf 1080981565829988419) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 1008906378532012072) (lf 13490512007) (lf 13490512007)) (node (lf 141302345490649) (lf 130851011411976) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42333143965709) (lf 3408225) (lf 9076843033735778336848) (lf 42333143965709)) (node (lf 11142112669538808283150) (lf 7896017190651223769104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162635) (lf 8855337974269622157364) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 17181016076) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940553) (lf 918841536031588368) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424645268) (lf 8264952076524132401176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 138005085061140) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 1153056754470141972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900678) (lf 918821190502998046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 7896125283639350624284) (lf 2056383) (lf 2056383)) (node (lf 5973401625) (lf 972878684984377400) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 17181491270) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 8707908139066776682552) (lf 9597689991)) (node (lf 30239724216359) (lf 5829873768000938803216) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1008901980485435436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3162479) (lf 1153052362060709992) (lf 918813498284261508)) (node (lf 131403384971407) (lf 8855401004873196158992) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 7896125307828606435400) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 107212584615960) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 8855446045267516456984) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609772716176) (lf 13154607172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952553) (lf 1153035863883120662) (lf 17248952553) (lf 17248952553))) (node (node (lf 10330573028832560988168) (lf 112163272884264) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309039) (lf 819741997224263710) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687640) (lf 1130517868967493702) (lf 123159866687640) (lf 123159866687640)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 8707691955289546227748) (lf 1597573)) (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 7527172388865490616350) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 140754334613612) (lf 1728667) (lf 1728667))) (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 1153040265016705092) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 8855148803294062952464) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 1080981565829988396) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 8560262102494514708488) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671497359) (lf 3441021) (lf 10671497359) (lf 10671497359)) (node (lf 16308953267) (lf 8264852997332330070040) (lf 16308953267) (lf 16308953267)) (node (lf 13624729743) (lf 936833943771676680) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 1098969578073276430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 810733698323677212) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 2097403) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974935) (lf 118758396592166) (lf 974935) (lf 974935)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1099005863433928740) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 1080973869248479267) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 918844288368394372) (lf 918829986595848232) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843423) (lf 1098959682065825800) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3473749) (lf 1099005865715630150) (lf 1006739467)) (node (lf 59926403915789) (lf 1008885487811002384) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 7896125293534955274286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 8707538819708075819020) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035389073414974177288) (lf 711647910458277904) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447589) (lf 1008889885857513496) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 16845488142) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7674737328758622568468) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782161559) (lf 89620801191966) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 7896017197248293535772) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 828753601303609382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716105588792) (lf 114362363281476) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 1153052357631524902) (lf 7231862348606289805445)) (node (lf 1351717) (lf 5756068777307456864272) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 1008916274136809512) (lf 14430036103) (lf 14430036103)) (node (lf 141302345474257) (lf 6125057697579801018376) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42334217805837) (lf 3514795) (lf 1108019662711341136) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 7527091316375616405520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 8855401024664405458996) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161865) (lf 7969732107153134878732) (lf 7584161865) (lf 7584161865))) (node (node (lf 3422740499) (lf 1008885487811190800) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 7896026202248525037592) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 738675561106538518) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363561) (lf 108861718052886) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759301653) (lf 963877533244899358) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 8855401011470265925660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 729161) (lf 138005085356088) (lf 729161) (lf 729161)) (node (lf 17248944352) (lf 130855843250256) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 1108019661100728376) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 6641530507245635469328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 918833285130780716) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 7674728314962298044424) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3375473) (lf 140753864851564) (lf 1171471)) (node (lf 1433745) (lf 702645107706527768) (lf 1433745) (lf 1433745)) (node (lf 130306960629957) (lf 8855401035659521736776) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1153051256375050252) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 6641539521041959993372) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 13959913552) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1153056754604359702) (lf 1990771) (lf 1990771))) (node (node (lf 119307280507029) (lf 98966985670700) (lf 119307280507029) (lf 119307280507029)) (node (lf 516143) (lf 1008893184392396830) (lf 516143) (lf 516143)) (node (lf 778323) (lf 140750777180230) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 17181802604) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 7969876235535350530084) (lf 1597575)) (node (lf 10478020865789331144716) (lf 1008906378532012067) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 7896125284738862252062) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3293515) (lf 1153049061109858372) (lf 84122371432583)) (node (lf 10920940896786378440740) (lf 819734300642836496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311039013061) (lf 7896017207143898185774) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 8781695088973470040072) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 819738698689347608) (lf 31339638579221) (lf 31339638579221)) (node (lf 999913480043151502) (lf 1130533257969762312) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 131957302051020) (lf 118757188632596) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 47832447049751) (lf 819740898585133084) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 963856087935975452) (lf 3825639449) (lf 3825639449)) (node (lf 122610110881991) (lf 1130504672546062372) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 17181229094) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 7969822193439333613606) (lf 4630683653)) (node (lf 999886538786652302) (lf 963882483530252364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 900818886352863272) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 91268592222216) (lf 1826975) (lf 1826975))) (node (node (lf 11476787339) (lf 3424599) (lf 8560262142076933308496) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 7379481334988652527632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 8855401021365870575662) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 107212047745040) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 7379481339386699038744) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078755400) (lf 1130504671069667342) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 8560226080294565445652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 107212987269150) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 7527091322972686172188) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1044926383417786406) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 16376168516) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 7969930289725995352120) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 6420151563962208682000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 1080976068271767592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942040) (lf 8707601867903835865096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112709673787531) (lf 3309923) (lf 9076843038133824847960) (lf 112709673787531)) (node (lf 12819226791) (lf 7527172381168909221904) (lf 12819226791) (lf 12819226791)) (node (lf 12249124497688531386380) (lf 8265042165009354391606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108807456308923179341512744) (lf 1098968478427414540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 7896107267041817853976) (lf 65424633258007) (lf 65424633258007)) (node (lf 114912724066449) (lf 1130538756467507222) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194321) (lf 130851950936086) (lf 16175194321) (lf 16175194321))) (node (node (lf 48932092846103) (lf 1080971123556745246) (lf 48932092846103) (lf 48932092846103)) (node (lf 499765) (lf 810734797835272222) (lf 499765) (lf 499765)) (node (lf 53332287234073) (lf 936856485035114564) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 127557845188696) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 819750800901554310) (lf 7895909104260166680592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 900819985864507436) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 9076680864566774104072) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 3539315) (lf 25840603766799) (lf 25840603766799)) (node (lf 16107552912) (lf 7379400274593406222360) (lf 16107552912) (lf 16107552912)) (node (lf 8117504253868195217548) (lf 8855446073854818779212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 91268994875406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973254165) (lf 15570526312) (lf 5973254165) (lf 5973254165)) (node (lf 16443662515) (lf 108862657576996) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094446217) (lf 112161125400620) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564831) (lf 7527055295275178770462) (lf 1564831) (lf 1564831)) (node (lf 1558297153620230170) (lf 138005085552720) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3195149) (lf 2097396) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 7969741127546529169444) (lf 90117)) (node (lf 972861642219094152) (lf 131948912074796) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17248542905) (lf 7896017198347805163550) (lf 17248542905) (lf 17248542905)) (node (lf 1810587) (lf 138005085618264) (lf 1810587) (lf 1810587))) (node (node (lf 22541129293831) (lf 3227973) (lf 8707800059272789360708) (lf 22541129293831)) (node (lf 31338833174565) (lf 6420178585559972954128) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 918844280247222316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 8707754990291166740488) (lf 1990819) (lf 1990819))) (node (node (lf 9961448981879765196806) (lf 3449251) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3691405331) (lf 711652306692849688) (lf 3691405331) (lf 3691405331)) (node (lf 14027415751) (lf 1130493675550572552) (lf 14027415751) (lf 14027415751)) (node (lf 7584194605) (lf 127552879132686) (lf 7584194605) (lf 7584194605))) (node (node (lf 810733705035423890) (lf 1080971123154092056) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651826838) (lf 819740897712603164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922882859028) (lf 15973179502) (lf 186922882859028) (lf 186922882859028)) (node (lf 134706416615604) (lf 130852890460196) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1597587) (lf 3473693) (lf 9076689887159191650340) (lf 1597587)) (node (lf 846763051944411276) (lf 918844288233209928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5167980613) (lf 8855446048566051340318) (lf 5167980613) (lf 5167980613)) (node (lf 6510338135) (lf 78074452492296) (lf 6510338135) (lf 6510338135))) (node (node (lf 684626317392527492) (lf 3490125) (lf 8707800060372300988486) (lf 684626317392527492)) (node (lf 7181017131) (lf 1080943082922639376) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 7896026214343152943150) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363464596172608782356) (lf 1080947480969150488) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1712209) (lf 10403020812) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 7231862348601457147924) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615582834835) (lf 918841536836894748) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 7527055294175667142684) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 1044925283906158628) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805122822326) (lf 127555697705016) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 1153022670817132582) (lf 13221568645)) (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 900819985864507432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 193520556818512) (lf 118756383326216) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 24740152582155) (lf 3473755) (lf 8707908152260916215888) (lf 24740152582155)) (node (lf 61026049810447) (lf 6715425569931664982032) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925323) (lf 7527172400960118521908) (lf 1925323) (lf 1925323)) (node (lf 16040911015) (lf 130851279847436) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 900799095143686160) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 7379508360984463310872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 747682760227078164) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662171728) (lf 1099005862360186900) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7895918115861830975622) (lf 900806791724818462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 7896107269240841109532) (lf 1564851) (lf 1564851)) (node (lf 53332287348761) (lf 882806692436803640) (lf 53332287348761) (lf 53332287348761)) (node (lf 25502253116) (lf 127556637229126) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 8560262128882793775160) (lf 2617434119)) (node (lf 1026919682161262724) (lf 7895891089861657165840) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 819750793317302316) (lf 44535120453641) (lf 44535120453641)) (node (lf 827427) (lf 8707610875103090622472) (lf 827427) (lf 827427))) (node (node (lf 112710479093893) (lf 3342697) (lf 1153056759033544792) (lf 112710479093893)) (node (lf 16040452239) (lf 8265060158517142978576) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582792) (lf 1098979473543856140) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 8855355973274968883224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085524113) (lf 16845684774) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952557) (lf 8560027923010472411158) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330428896601853558792) (lf 109955995164712) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548445) (lf 1080950779504033822) (lf 1548445) (lf 1548445)) (node (lf 119311441666201) (lf 134153573195844) (lf 119311441666201) (lf 119311441666201)) (node (lf 3416479) (lf 17181638744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 7305739405685070168100) (lf 1138821)) (node (lf 237595) (lf 918841538044854318) (lf 237595) (lf 237595)) (node (lf 2105533) (lf 7896026205547059920926) (lf 2105533) (lf 2105533)) (node (lf 1826971) (lf 1108013062084804712) (lf 1826971) (lf 1826971))) (node (node (lf 40134926016521) (lf 3211591) (lf 8560262135479863541828) (lf 40134926016521)) (node (lf 57728185999399) (lf 7526983229984559317008) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 1008918473160097836) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 7379409281792660979736) (lf 12148170899) (lf 12148170899)) (node (lf 14027382927) (lf 1130504670667014152) (lf 14027382927) (lf 14027382927)) (node (lf 7315497005) (lf 6789149494732342476814) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 89620666974236) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 1008892084880736284) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 16510050422) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443539636) (lf 101166210285606) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1098997067340775460) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 1008916274136809507) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 117653515894824) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815))) (node (node (lf 900803498022609030) (lf 3375445) (lf 1098997069622476870) (lf 900803498022609030)) (node (lf 1053937981793255562) (lf 900799095143497744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107668906121) (lf 7896107279136445759534) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 6051198665889813790732) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 878285499884830736) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 900803493190008856) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 936833944040112140) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 7305793440084505690132) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171548823) (lf 1080953531236483100) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 6715425576528734748700) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 138005085192228) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 135252279214136) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 8560262118987189125158) (lf 11074183301)) (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1080963973643681832) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345490641) (lf 16375676936) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217707533) (lf 3440993) (lf 1153049061915164752) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 8264952072126085890064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 8265060178308352278580) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 6125057699778824273932) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 963849490866397200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 8855247886883911794712) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 1107970730417373204) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 90170020102166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 8265060165114212745244) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 1044936279022436408) (lf 6510288969) (lf 6510288969)) (node (lf 210014103650366) (lf 118761215164496) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 1099005864776106040) (lf 10134560903)) (node (lf 25841275035655) (lf 702640709391581200) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933703852101) (lf 1080959575597105196) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 8707691939896383438856) (lf 1925349) (lf 1925349))) (node (node (lf 918820095555379338) (lf 3211631) (lf 1108019664321953896) (lf 918820095555379338)) (node (lf 131404458746023) (lf 8855446040869469945872) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 8707908114877520871436) (lf 7449960523) (lf 7449960523))) (node (node (lf 1946329093) (lf 783709901133471768) (lf 1946329093) (lf 1946329093)) (node (lf 105015777091751) (lf 711654505716105244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 16845930564) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 9076770944255903072278) (lf 16175145169) (lf 16175145169))) (node (node (lf 10330573028832560971784) (lf 123158389325864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309023) (lf 900806791724892190) (lf 4228309023) (lf 4228309023)) (node (lf 119311374549144) (lf 1044943975603830854) (lf 119311374549144) (lf 119311374549144)) (node (lf 3547567) (lf 17181769832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1098979475154468900) (lf 1138823)) (node (lf 1269907) (lf 1008905279020490804) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 7896107270340352737310) (lf 581699) (lf 581699)) (node (lf 2056395) (lf 138005085798510) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 8707908145663846449220) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 79167790317584) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 1080987063388209196) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 8707836055084459556872) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745239183) (lf 3473789) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 8855148807692109463576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 1130517864806744072) (lf 14966907023) (lf 14966907023)) (node (lf 1080994218402152652) (lf 82473304375316) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47830836387863) (lf 783712101566103580) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 819740897712635932) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038389123694614) (lf 747687708499165220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974903) (lf 127554489745446) (lf 974903) (lf 974903)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 1153049058962374692) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 1080973869248479299) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 1008901980485435432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 1153002877594271752) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3539285) (lf 1153049061244076102) (lf 9597722763)) (node (lf 11068316684945203691532) (lf 1080943082922672144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 8265060175009817395246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250851340) (lf 878288798419763216) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101716973625493) (lf 1080947480969183256) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 738675560569667598) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 7969885233938512265236) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 107212987236382) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 8264952078723155656732) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 1130504672680280102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 118760409858116) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1153056755678101542) (lf 1105927)) (node (lf 29140078370853) (lf 5829855753602429288464) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 1080973869248479272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345441489) (lf 6789140484234552836104) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 140753864622160) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 7896026197850478526480) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 8855446060660679245876) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161833) (lf 8560027917512914272268) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948497) (lf 828747553654112278) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 114359276273686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945346069) (lf 1008893184392585246) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 140754334187576) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 16376266832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 140753864425528) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 6715317483540607893520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 963869282075574316) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 7969876220142187741192) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204107) (lf 3408241) (lf 1153056760509939822) (lf 17043571204107)) (node (lf 1974447) (lf 6420169582758764707864) (lf 1974447) (lf 1974447)) (node (lf 121509793800333) (lf 8855446071655795523656) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 140753864065036) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 918823944382414872) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 7379409283991684235292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 16846028880) (lf 14430134419) (lf 14430134419)) (node (lf 1666396741031313458) (lf 91270471270436) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 101715094462601) (lf 100066497314860) (lf 101715094462601) (lf 101715094462601)) (node (lf 516127) (lf 1080950779504066590) (lf 516127) (lf 516127)) (node (lf 778315) (lf 1044949473161969744) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 135255903092846) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 8560172045895129923620) (lf 1204363)) (node (lf 1279055281468424212) (lf 1008906378532118582) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630403) (lf 8265060166213724373022) (lf 1630403) (lf 1630403)) (node (lf 15101304989) (lf 7231754255613330292744) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3375437) (lf 1153051260133146692) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 900799095143464976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035269) (lf 8264952088618760306734) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1099005861554880520) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286629) (lf 900803493189976088) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074081079438) (lf 134150821576712) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307833233612) (lf 129752305074196) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84022336846697872777953286) (lf 900805692213452828) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825541145) (lf 1008892084880769052) (lf 3825541145) (lf 3825541145)) (node (lf 122610110881943) (lf 882795697320525860) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259798) (lf 107764488110136) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 8560118003799113007142) (lf 4630814725)) (node (lf 999903581552459926) (lf 1008918473160097827) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736550504451858498) (lf 918833285130780712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3490135) (lf 8707836094666878156880) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 7527055287578597376016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175328511995280900106) (lf 8855446057362144362542) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638257863) (lf 114358605185036) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956877) (lf 783715955024183312) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 7527055291976643887128) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716465226405969936) (lf 1044920335231418382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946257) (lf 1153035863748902932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 783715955963707422) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 7896026204447548293148) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1130533259983028262) (lf 6510288983) (lf 6510288983)) (node (lf 3113068) (lf 135253084520516) (lf 3113068) (lf 3113068)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 8560226100085774745656) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 6641512492847125954576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 1008923970718318632) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564942032) (lf 1153011673687425032) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093899) (lf 3342691) (lf 1153049062452035672) (lf 112710479093899)) (node (lf 11745419407) (lf 7896107262643771342864) (lf 11745419407) (lf 11745419407)) (node (lf 12249124496039062568972) (lf 8855337975369133785142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992019110461640) (lf 1153011673955860492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 8265042148516679974936) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353741) (lf 11007123492) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 16375791638) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 10939105320) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 900806791724859422) (lf 4094009373) (lf 4094009373)) (node (lf 6510288921) (lf 1130517868833275972) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 129756868477016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 1035927981531652258) (lf 8264843985735028801552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 918834384642424876) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7526974227183351070744) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 8855446079352376918102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 101164599672846) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 1008889885857701912) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 8855148809891132719132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922882973764) (lf 16846225512) (lf 186922882973764) (lf 186922882973764)) (node (lf 16577880275) (lf 114360215797796) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280490633) (lf 112163272884268) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 1130538760359821392) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 17181884534) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3375377) (lf 8560036937906308562980) (lf 155659)) (node (lf 972878684850667668) (lf 131954482479148) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2105535) (lf 8264952079822667284510) (lf 2105535) (lf 2105535)) (node (lf 1827027) (lf 1130533264412213352) (lf 1827027) (lf 1827027))) (node (node (lf 40133315338247) (lf 3293509) (lf 1098992671441682500) (lf 40133315338247)) (node (lf 22542605918217) (lf 6641539514444890226704) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 1008916274136809516) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 1153030365385375752) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717969971) (lf 711652306961285144) (lf 7717969971) (lf 7717969971)) (node (lf 14027415695) (lf 747682759421771784) (lf 14027415695) (lf 14027415695)) (node (lf 62129722466349) (lf 135249460641806) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810731505810817156) (lf 734173611149213724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 900805692213231644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1999003) (lf 1761367) (lf 1761367)) (node (lf 16443654324) (lf 16375906340) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 1153030367264423972) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 963880277192015907) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 95660598984744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 6124958618387998687240) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3178833) (lf 1153035867104346182) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 783705503087034384) (lf 7181033515) (lf 7181033515)) (node (lf 128107668971721) (lf 8264961095818015064110) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 78074720927756) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608667668) (lf 783709901133545496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 53331750395977) (lf 16845471756) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960495) (lf 7969732111551181389844) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 963856087936163868) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 7895990175650529263644) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815065) (lf 129754720993336) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 352291) (lf 1008923970718318659) (lf 352291) (lf 352291)) (node (lf 14430052551) (lf 918834384642424872) (lf 14430052551) (lf 14430052551)) (node (lf 193520556769360) (lf 127552476479496) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 24740152582149) (lf 3318163) (lf 8781695128555888640080) (lf 24740152582149)) (node (lf 34637770711055) (lf 7379508356586416799760) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663115) (lf 7896107282434980642868) (lf 1663115) (lf 1663115)) (node (lf 16577781959) (lf 16375709708) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697043081) (lf 900827137522073616) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 7527082313574408159256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 828747553519894548) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792662138960) (lf 1153049057888632852) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 8265042150715703230492) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 1130511270958104632) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 16376184902) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 8781623057767711047736) (lf 4764917767)) (node (lf 1026919682161262724) (lf 8264825971336519286800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 918829986595848236) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 1153012773199069192) (lf 843843) (lf 843843))) (node (node (lf 702640716170477700) (lf 3244397) (lf 1099008067020619880) (lf 702640716170477700)) (node (lf 96218744414351) (lf 8855355968876922372112) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 8855401025763917086774) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033566408) (lf 1153022669072302092) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1946361877) (lf 83565836787736) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 8265105198911463276568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178546321) (lf 12349300792) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177937) (lf 9076536757075279380502) (lf 16175177937) (lf 16175177937))) (node (node (lf 10330573011789929414664) (lf 109964249595944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058205) (lf 783713199668428830) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 1130538759554515012) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 129757942218856) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 7969822192339821985828) (lf 1204357)) (node (lf 253979) (lf 963865988708352046) (lf 253979) (lf 253979)) (node (lf 2105529) (lf 8264961087021922041886) (lf 2105529) (lf 2105529)) (node (lf 1728715) (lf 140753058881640) (lf 1728715) (lf 1728715))) (node (node (lf 40134926082057) (lf 3227975) (lf 8707836088069808390212) (lf 40134926082057)) (node (lf 57727112241161) (lf 7895918111459421437968) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 1080976068271767596) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 9076734907762302648328) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3391869) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 7526983234382605828120) (lf 16308936883) (lf 16308936883)) (node (lf 16040845521) (lf 1130511267736879112) (lf 16040845521) (lf 16040845521)) (node (lf 110016382146554406048989228) (lf 7674593210272011567118) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 89620667007004) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655861) (lf 1080949679992406044) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 16846340214) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 108862791794726) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 9076770951952484466724) (lf 2483101701)) (node (lf 1302559) (lf 1008916274136809539) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 123151745122344) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 7674512142180183867400) (lf 778271) (lf 778271))) (node (node (lf 900803498022609028) (lf 3391829) (lf 1153040265150922822) (lf 900803498022609028)) (node (lf 59926403964965) (lf 918813493921415184) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 8265042160611307880494) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 8707529812508821061644) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361882121) (lf 702640711203520528) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 918817891967926296) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 1044920335097200652) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 7969876226739257507860) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615582834823) (lf 1080949679992627228) (lf 100615582834823) (lf 100615582834823)) (node (lf 499739) (lf 7379508363183486566428) (lf 499739) (lf 499739)) (node (lf 9076798002144061571270) (lf 140748495478820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716105719896) (lf 17181376568) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 918844280247222312) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709890961617) (lf 135249057988616) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 24740957888517) (lf 3473761) (lf 1099008065410007120) (lf 24740957888517)) (node (lf 11142328842320922066958) (lf 8855247882485865283600) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162629) (lf 8855355988668131672116) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 7231862344203410636812) (lf 7584161895) (lf 7584161895))) (node (node (lf 1204243) (lf 963877532305375248) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 7379517368183718068248) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 10403102742) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107217) (lf 91269531746326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 963857187447529502) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 8855355975473992138780) (lf 1466523) (lf 1466523)) (node (lf 794713) (lf 1130533261190987832) (lf 794713) (lf 794713)) (node (lf 1720439936224313406) (lf 127557308317776) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1153049060304551992) (lf 11208302727)) (node (lf 56628003282983) (lf 702640709660016656) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 819754091852234796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 1153022668803866632) (lf 1990885) (lf 1990885))) (node (node (lf 918820095354028164) (lf 3285391) (lf 140753864818792) (lf 918820095354028164)) (node (lf 131403384938639) (lf 5829873772398985314328) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1153049057351761932) (lf 16040960235) (lf 16040960235))) (node (node (lf 3557007381) (lf 810731499300347928) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 711654505984540700) (lf 101717107859607) (lf 101717107859607)) (node (lf 712787) (lf 13288824902) (lf 712787) (lf 712787)) (node (lf 17248952529) (lf 8707908120375079010326) (lf 17248952529) (lf 17248952529))) (node (node (lf 84122774184073) (lf 131952334995496) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 918821190502809630) (lf 516151) (lf 516151)) (node (lf 1008925627905540248) (lf 1130531063107223622) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 16376496236) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 9076626836764408348708) (lf 1204359)) (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 8265042151815214858270) (lf 614467) (lf 614467)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869320014209030) (lf 3408201) (lf 8781695121958818873412) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 783705503087001616) (lf 57728185999369) (lf 57728185999369)) (node (lf 119310502125705) (lf 7379508373079091216430) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 1153040260990173192) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3506557) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 83565836828696) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 1044920334828765192) (lf 16040648847) (lf 16040648847)) (node (lf 131957302051044) (lf 90169885884436) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 47832447000599) (lf 878297595318222876) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638497305) (lf 900805692213264412) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441748167) (lf 1130494776941264932) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 129753513033766) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 1153051257985663012) (lf 4630618117)) (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026930679425286276) (lf 1080959575597105192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827031) (lf 82472499068936) (lf 1827031) (lf 1827031))) (node (node (lf 11476770955) (lf 3359063) (lf 1153051260267364422) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 6641611572038928285712) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769480) (lf 8855355985369596788782) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851336) (lf 89619861667856) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702591025317) (lf 6641611576436974796824) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 1130494775464869902) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796782) (lf 8560181044298291658772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 89620801224734) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 8855247889082935050268) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 882796796832153638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206715166064696) (lf 127556503011396) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 7969876246530466807864) (lf 1006706695)) (node (lf 24741763391493) (lf 684626310882066448) (lf 24741763391493) (lf 24741763391493)) (node (lf 1646665) (lf 963882476215304232) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191888) (lf 7969732104954111623176) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 8707908156658962727000) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 8264961079325340647440) (lf 11745452175) (lf 11745452175)) (node (lf 12249124497688531386436) (lf 7527172402059630149686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129453998121) (lf 8707601870102859120652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 8855256894083166552088) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1044920335768289302) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 118757322850326) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759301641) (lf 1080953531370700830) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 86864371712030) (lf 4094074925) (lf 4094074925)) (node (lf 729113) (lf 891820488761327684) (lf 729113) (lf 729113)) (node (lf 3187075) (lf 135253889826896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 7674737355146901635140) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 7379400270195359711248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1008905279020367916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 8560172030501967134728) (lf 1990887) (lf 1990887))) (node (node (lf 25839664226315) (lf 3457393) (lf 140753999134838) (lf 25839664226315)) (node (lf 16174669969) (lf 6641530511643681980440) (lf 16174669969) (lf 16174669969)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 82472901722126) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 918817891968114712) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309182611) (lf 14496784472) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280507017) (lf 109955995164716) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 6641611579735509680158) (lf 1564855) (lf 1564855)) (node (lf 778267) (lf 1130531063778312272) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 17181818990) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 7969885242734605287460) (lf 1335435)) (node (lf 1279055281468424204) (lf 1080963977066709046) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1663171) (lf 8855355976573503766558) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 7674476113383164837896) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3391821) (lf 140753864523844) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 918813493921382416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455598217) (lf 8855247898978539700270) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 9076842994153359736840) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3408255) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 918817891967893528) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159822) (lf 138005084962824) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 131957302001868) (lf 16375775252) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 84023517546404981246148614) (lf 900827138327379996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1080949679992438812) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 891802896575283236) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259766) (lf 108863999754296) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8707691956389057855526) (lf 9463472261)) (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027664485213765386246) (lf 963869282075574312) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1585320401457315920) (lf 107761266884616) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624500363) (lf 3359067) (lf 1098997070293565520) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 7895990169053459496976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679563) (lf 7896026217641687826484) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 118756651761676) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 7895990173451506008088) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755344) (lf 10403086356) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913489) (lf 8560262109091584475156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 878297595452440606) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 8264961085922410414108) (lf 1548459) (lf 1548459)) (node (lf 729175) (lf 138005085208614) (lf 729175) (lf 729175)) (node (lf 25502253116) (lf 17181474884) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 1098992670636376120) (lf 1543626759)) (node (lf 98967120789636) (lf 6715299469142098378768) (lf 98967120789636) (lf 98967120789636)) (node (lf 40136939708425) (lf 1080981565829988392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564909264) (lf 6789149491433807593480) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 86321394720901) (lf 3178857) (lf 1099008065946878040) (lf 86321394720901)) (node (lf 16040452263) (lf 8265042144118633463824) (lf 16040452263) (lf 16040452263)) (node (lf 12249124497688531337228) (lf 7896125297933001785398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131957033582820) (lf 7674593209172499939340) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7748434236364146507923) (lf 702645109250031640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 8855337958876459368472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556881) (lf 16845668388) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 135249997512726) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945329673) (lf 13086588968) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 918821190502776862) (lf 499757) (lf 499757)) (node (lf 5973286937) (lf 1044942876092203076) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 130856380121176) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 1153030369411907652) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 963870381587218476) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 7674737322161552801800) (lf 1925315) (lf 1925315))) (node (node (lf 25840603750407) (lf 3375481) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 7895909108658213191704) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 10402988040) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 108861181181966) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 1008913529116033048) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 85764860084252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257321074708) (lf 15838576667) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16577880243) (lf 118758262374436) (lf 16577880243) (lf 16577880243))) (node (node (lf 119309428007061) (lf 117660831105068) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 140751448268880) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 6789149506826970382372) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 8707610890496253411364) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 819750800632234030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548473) (lf 8855247890182446678046) (lf 1548473) (lf 1548473)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019))) (node (node (lf 22541666230281) (lf 3342661) (lf 9076734940747651481668) (lf 22541666230281)) (node (lf 57727112241189) (lf 6715326490739862650896) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 1080973869248479276) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 7969930263337716285448) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 6420178589958019465240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966988999) (lf 1130494775062216712) (lf 14966988999) (lf 14966988999)) (node (lf 7315693613) (lf 6125057700878335901710) (lf 7315693613) (lf 7315693613))) (node (node (lf 810733704834072708) (lf 711654507528044572) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 918820090991149084) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 2056436) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 135250937036836) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8560262117887677497380) (lf 1089541)) (node (lf 990895282651873428) (lf 963880277192015939) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907840344261) (lf 98959536521256) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338079) (lf 8559928836122088685576) (lf 6510338079) (lf 6510338079))) (node (node (lf 900799099506311300) (lf 3211601) (lf 8560262136579375169606) (lf 900799099506311300)) (node (lf 11745452171) (lf 810727101253910544) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 8855256906177794457646) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 6124958620587021942796) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 734170311808974864) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 810731499300421656) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 747682759690207244) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927727) (lf 8560027921910960783380) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421443301511) (lf 1008892084880957468) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 8264925057125391384604) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 1130533259848810532) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 130854232637496) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 8707800042780114944038) (lf 11074117765)) (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 963870381587218472) (lf 15503794375) (lf 15503794375)) (node (lf 123710025179345) (lf 129751499767816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 24740957921293) (lf 3375457) (lf 1099005866386718800) (lf 24740957921293)) (node (lf 61026049777679) (lf 7527082309176361648144) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8265042163909842763828) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 135249326424076) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940557) (lf 918813493921603600) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 7896017195049270280216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 1044920335634071572) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792527921232) (lf 140753864130580) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026202252887867526) (lf 900827138461597726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 8855337961075482624028) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 1130517868027969592) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 135253218738246) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 1098997068682952760) (lf 4765048839)) (node (lf 1368103) (lf 8855121781696298680336) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 963865983540641836) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 7969822176946659196936) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3309933) (lf 1153051262549065832) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 8265105194513416765456) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 8855446061760190873654) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8560226075896518934540) (lf 1925227) (lf 1925227))) (node (node (lf 3556974613) (lf 89620398571544) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957927) (lf 8855401009271242670104) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353681) (lf 16845832248) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 8707691947592964833302) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573028832560988180) (lf 112161125400616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 810734797835304990) (lf 1564735) (lf 1564735)) (node (lf 123159866687688) (lf 936857584546742342) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 16376463464) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 8560118002699601379364) (lf 1335429)) (node (lf 1286299) (lf 1008901984982138926) (lf 1286299) (lf 1286299)) (node (lf 140750240579768) (lf 8855256897381701435422) (lf 140750240579768) (lf 140750240579768)) (node (lf 2056403) (lf 140754334580840) (lf 2056403) (lf 2056403))) (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 1098997069488259140) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 8264852992934283558928) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 1008923970718318636) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 7895918115857467949080) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 1130512367248523272) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873101) (lf 8560036925811680657422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830433718291) (lf 107212853051420) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772715033) (lf 783712100156801052) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038939215151174) (lf 2097307) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974963) (lf 114360350015526) (lf 974963) (lf 974963)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 1008916280780783688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026932878649893058) (lf 131948911886376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321431) (lf 8559955857719852957704) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3424597) (lf 8707908146763358076998) (lf 1138699)) (node (lf 59927477723173) (lf 963849490866208784) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 8855337970971087274030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 6051207673089068548108) (lf 7449927719) (lf 7449927719))) (node (node (lf 1224988445433233416) (lf 878287698908119056) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 963853888912719896) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 10403037198) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 8560172037099036901396) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879239) (lf 1080971123422527516) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 7527082315773431414812) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 140754334023716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105719864) (lf 108864805060676) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 1153049059096592422) (lf 13221798021)) (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 963880277192015912) (lf 15503909063) (lf 15503909063)) (node (lf 141302345474265) (lf 17180983304) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42333143932933) (lf 3490145) (lf 1153051260938453072) (lf 42333143932933)) (node (lf 11142328850567594852366) (lf 7379517363785671557136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274537) (lf 7305649320498383061004) (lf 7047274537) (lf 7047274537))) (node (node (lf 1543675923) (lf 1008885487810928656) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 16845553686) (lf 16175079633) (lf 16175079633)) (node (lf 16175194349) (lf 101165136543766) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 963857187447791646) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 8265105201110486532124) (lf 2056371) (lf 2056371)) (node (lf 6510288921) (lf 1071957876786708536) (lf 6510288921) (lf 6510288921)) (node (lf 17248952545) (lf 129756331606096) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 1099008063799394360) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 6420169578360718196752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 900818886352863276) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 7305793433487435923464) (lf 1876163) (lf 1876163))) (node (node (lf 918820095555379332) (lf 3309935) (lf 1153056760107286632) (lf 918820095555379332)) (node (lf 8781505959233624260750) (lf 702645107438092312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8265105225299742343240) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1099008060846604300) (lf 15906726091) (lf 15906726091))) (node (node (lf 3556941829) (lf 900803493190197272) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 942163) (lf 16845946950) (lf 942163) (lf 942163)) (node (lf 9445818464107210014928) (lf 1153049058022850582) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094462613) (lf 95668450738220) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 963857187447603230) (lf 4228243487) (lf 4228243487)) (node (lf 123159866572952) (lf 138005085470790) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178761) (lf 135255768875116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 7305793448880598712356) (lf 1335431)) (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8855337962174994251806) (lf 680003) (lf 680003)) (node (lf 9224371956932425629850) (lf 138005220065398) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 9076843027138708570180) (lf 79791760605869320014209028)) (node (lf 10920724715757726105608) (lf 810727101253877776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147913) (lf 7527082325669036064814) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3539325) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 810731499300388888) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159878) (lf 1130531058946473992) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994218402152652) (lf 101165002326036) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47830836371463) (lf 819744752848519196) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825639465) (lf 918820090991181852) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 828752501791981604) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 135251071254566) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 1153056755543883812) (lf 2483200005)) (node (lf 855771350710796430) (lf 963882476215304259) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878448541828) (lf 819754091852234792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967038111) (lf 90169080578056) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3408215) (lf 1108019662040252486) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 6715398548333900709904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443753096) (lf 8265105211006091182126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 101164465455116) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250834952) (lf 89619861700624) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025301) (lf 6715398552731947221016) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 828747553117241358) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1098987170662236180) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 86865915248670) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 7379517370382741323804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798001593970114710) (lf 972868789379727398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 129755526299716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 8560172056890246201400) (lf 1543577607)) (node (lf 55528357437477) (lf 684626311150501904) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 1008918473160097832) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 8560027915313891016712) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321394720907) (lf 3195235) (lf 1099005866923589720) (lf 86321394720907)) (node (lf 16040452267) (lf 8855256889685120040976) (lf 16040452267) (lf 16040452267)) (node (lf 12248998395249496195084) (lf 7896107283534492270646) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047028777) (lf 8781388846397831544844) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 1080943082922860560) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 7527172385566955733016) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178579145) (lf 1107970730551590934) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248952559) (lf 129752439291926) (lf 17248952559) (lf 17248952559))) (node (node (lf 48929945346057) (lf 1080950779504255006) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 783713199668396062) (lf 4094074909) (lf 4094074909)) (node (lf 6510288969) (lf 1130512371275055172) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 17181573200) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 7969885260326791331908) (lf 11208417415)) (node (lf 100617059360903) (lf 7526974222785304559632) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 1080962874132037676) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 8707745983091911983112) (lf 1892547) (lf 1892547))) (node (node (lf 25839664226311) (lf 3482023) (lf 25839664226311) (lf 25839664226311)) (node (lf 1974417) (lf 6715317487938654404632) (lf 1974417) (lf 1974417)) (node (lf 8707854109071898132676) (lf 8855401037858544992332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 90169483231246) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321931657349) (lf 918841536568459288) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 16846094424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007063) (lf 109964249595948) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564847) (lf 7379481342685233922078) (lf 1564847) (lf 1564847)) (node (lf 680011) (lf 1130533262801600592) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 16510779510) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 8560181053094384680996) (lf 1597579)) (node (lf 103914386137229) (lf 918844280247222307) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 8265105202209998159902) (lf 1728707) (lf 1728707)) (node (lf 123160135041180) (lf 8559919828922833928200) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110511187370117) (lf 3440973) (lf 7969930297422576746566) (lf 110511187370117)) (node (lf 1400875) (lf 963849490866176016) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 7379517380278345973806) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 963853888912687128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065127054) (lf 1130538755527983112) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 135249863294996) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 918823944650850332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 6641611578635998052380) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 1130512369127571492) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928128694) (lf 114361557975096) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 1098979475288686630) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1080976071694614604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736542807803314182) (lf 1008905279020367912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1585320401457315920) (lf 108860778528776) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9076770976141740277840) (lf 7453250302387237781643)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 8264961099116549947444) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 127552744914956) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956873) (lf 810737552788455440) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 8264925054926368129048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078722576) (lf 16845537300) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 1098997066267033620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 810734798842003486) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 8855256896282189807644) (lf 1548443) (lf 1548443)) (node (lf 5973401625) (lf 140748629696550) (lf 5973401625) (lf 5973401625)) (node (lf 3113020) (lf 114362497499206) (lf 3113020) (lf 3113020)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 9076734934150581715000) (lf 2617368583)) (node (lf 125356406513826) (lf 7379382255796850196496) (lf 125356406513826) (lf 125356406513826)) (node (lf 48933703852103) (lf 1080987063388209192) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214430691536) (lf 7969741112153366380552) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112709673787525) (lf 3211625) (lf 1108019663248212056) (lf 112709673787525)) (node (lf 12819226767) (lf 8855337954478412857360) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 7969822179145682452492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7896125281440327368728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579089) (lf 11140382747) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177961) (lf 17181098006) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846101) (lf 95668450738216) (lf 48932092846101) (lf 48932092846101)) (node (lf 499741) (lf 963857187447570462) (lf 499741) (lf 499741)) (node (lf 123709622509769) (lf 1130531062973005892) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 16376332376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3178821) (lf 7969930296323065118788) (lf 1122313)) (node (lf 1035927981061849222) (lf 711647908646338576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 1008906378532012076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 7969885227341442498568) (lf 1925283) (lf 1925283))) (node (node (lf 9961376916589078724614) (lf 3408249) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3557187603) (lf 8264843990133075312664) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 16845438984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564993069) (lf 114358739402766) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6641530511650192507012) (lf 1080947480969109528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 783712100156768284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922882973716) (lf 15838961772) (lf 186922882973716) (lf 186922882973716)) (node (lf 16309182643) (lf 127554355527716) (lf 16309182643) (lf 16309182643))) (node (node (lf 119309428007049) (lf 123158389325868) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 8855220868584682405918) (lf 12819226783) (lf 12819226783)) (node (lf 1810635) (lf 1044953871208480856) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p36119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c229522d801a00240e0522b8012070a914c243051209c48ed809291db1a0c33a82db00e609f2420c19d108220464768810a44f12ac05543498aa246921a2c34907760d12912c635088a16b2911c62f0cad458e03d9162a443153c90fc6310cb5487624d86970db53c5e01e80a3002603a20e4c1c91e2e07747d041c983b6078478c41c5839200540e2521ba43648747bf828f1f45487614982951ee9486e7228e3b052238da90cc249008e09723c5c4bd0a3107660ec8f191f4207447aa41d98f163c5c0ec8f128f17077c0e98f4e8f0b1e2c33687848e3b006c06d91168e331c743358718a42f032c8ce870b242b0ae4909c91310a723dc42952118a3e145c05d8122a41f0a8416742658d4a0992906c0b301c9482e3ba8782a413045c0124ee981963ba2903c3fb06f548160a981c2a40719a4900c66b0e69444688882cea3ff032c5e548e390f6238a8fec69d229d42f63ea88dca0bb41748634259848200cc1588258a0bb42f43d5905ca3f71dd489f51f982a606128fbc0b3024547d631a86168f4702cc074479f8f3e19d43d151278422449c30b51f18bf647c28f9c6310cae47c62ff85168cbf106430c8436847718e411d465d8cbe17ec32e4879876e21f443c51ef86c2247c436c90310d947b620c86a1086d08f61ff823c8453083c11451eb8c66195a8e7c05b239d47a61a8827291131fbc3eac7d5111210fa8f3c0170d0947960968fd2a1bf1ad421fc413087d10be20c842e85c30b8439a5071a0e21eac86f51e38826019c22051e186120f428efc1f5230547760268180a3b720f43f751d982b6165c2bb51d78c6214628eac6c300da09f241bc83723a724243f851d1907a23728e7c413087e02448e6c889120e1fba48cc919123622aa8e5c47b08c2343a6a4cdd1063a35228e4c57b238f2444457c903115d471620c84a12387010c21a51c18efe0f428dfc69b0e961c528dec6b70db924363bc87808fc724343f188c90c81240648887b10fcb1f9448044258822109221dc413087546ee4838888a373180c30a84f8a36f0d4462151b5848209628d9c3d90f7946c603d8518a35f1e043bbc7b70eed46b66c58d750f4a35e28d5c4110d1211b421251a9897a13e28d3c69b0f01469631886568eef1ddc30b51a3863a1a2c01b825a81df054c0c040eb81d6002c077511587fa44528d0c20d07d60644118519f8f221f128cec3dd23371c2c3e05199842208ea8c7c5cb0c79463638091088313456c4164183830600340c440ad84920104351833504c502ae05680090155460e03580aa8fb3013421847d7800e1f643eb44e3816e138c0744f8d8c863d4e3e58efda1fa231a40bc8cb0503240c40b40858d2e10ba040c05700b2016c02a805301023bf47a88f8d05b6092c8cb8fc3010a1b1c7e387a71f3a0db413c4085a32e3f0c125919305023e741bc87a71f8d020e3458258810304b402b805501023d4c2858ef4810304b402c805500a6020477f8f8f05b61b248cb916d23263f341bc8f9f0f4e3f52040c0830102021402c805500a6463436491832326463c285919723323c0a8c7c6c92326460c16d918f23333c043d58efaa327092c8cc51838836460a8c7c24b0d920b6c781848f231e464a8ccc36d04fd463e8c7827ea32f092c35e827c85cb02e41728122a32b0c441e851938836123c35d8452a17f0c241be505f809a061282dd0bf20b2416c3d2905ea17f42fc85c87a9219142fe3d587a7217d46460a981c6a31f06c458d518d8a163be28c5c4190492013c01248e9920e23a2283c5030a0e169430b51898d4a013c2194885918a22128c3c909106d46163ba87a0a307167c2468452a30305541e8517f8b3a1e8205fc215017d45d616c82d307a120ce30c84bd0a8613e23f5c8330c861fac4694829a2ea20a28bec6c704fd45ee1258280a2f3054c0e051778aaa195a8bac91b118d45ce33d8782a2e3143c28a8fbea2df457c321423d8c720844090823ca2b3083c8ac516d84961b24140516b8c32155427c47fb91f61fea8abc20f22ad239647d88e4a2d31dd43c051678c3213e2433c7eb10cd45964848880a2c71b2413f48b5923622d28b0c81f1191213e487884ea2bf440c464515d916a246c48548bb91a222ea8adc7e51171456630e915787c608a28aac865120620828a9c8811212237a8a8c3d90f7d453e3768714a29b23d43a1514b90ca240c48851498d721b6a372c6690f391b8e37186690dc9451e7d48fdf0f563f9a8a2c3972287094c7ba51418fd2245289fc6bf0f3923d648c891b11e11f9e3f388f4a27b0f6c88d513ba1fa242a89cc91d220644de1eb87bea26b0e141e582eea267038c1145131849a093c1e8512f8982185a896c6d30e8944ae1438f868fdb1fb44348360a2531f9c4048132903f243c40f512782b608ea431c90f10c5449620e841f0c2d448e2de91218ada15fa88fd1050e8d447638182b8a2371c0c3e0421b8416086a88cc3e502f2089a88bc229044a0f940c25115842206a411d51138d4210d241ec907107923563ea88d50ccd44463e5892110bb23dc42e510f859e23c442bc91b10ad44360a98024a217084411e51098e86441e3e0910591e6440e487890ca203246c41450ff924620c64688830a1fb246c48c50fb8cce237448388d48fd31fa441250f9903e243c4034227841e089a87bc4bf09ed) (ReplayFast.packedGroup 6 0x1f5a43bd1a50c6221da914d2b90f4e40b290bc69b0e251dde8928776a37f01dc979519f80e248ca899c0592451445e1079116a23b1afc963491b8d5a498a487c3dd242d242637691be920f0f7488e490388324be247dc07325d923e601e92ea91ef01a497048db83fa494a46cc6b7108123460319290919f1a4c93e48c582764922461c41924892306033923c917f019c95040838482020a45ec629233d08be106822e84670834119487d8c3a44ca12dc24104b50876105821c8433082c10c4231841a08c213ac24304e909be121826e8883104c2204271848609c2221c4130885209e43e8826903721f440d480b90fa202a451c8d1119d21ee46888a28fc321ec3f047f590f61fd225dc8c509751f7e46287de9123231444847fd918a1ff2450c8f71141225e47b8896909723dc425480991ee2022432c90310c921c648788708fbb243c3ee489d921e2272439c91b10e521a648d8868915323ec454430792120c1a3fcc9090ff11f4e48387d28ee723e43b9466791b6199a44cc8d90ccd17e646085f890eb230c2fc4873917a17e2438c8bf0bf112ee44c84ba876f21cc1db486190ea0eda3eec871076d0c1e4308306800f1f7400347db8fb6001a3e9c7d3000d1f7e3ef80068fc31f8400352478d36491a97fc67b0e294a0e0309282a4ab07f492a523180f248c297ec1ff244d499e03392668707106c1c1525d88ce4972132c24904c909663478258a3b3107c8ec50df80ce437a8d1c29123451f6620c87d8810b106404242e580e60b920aec21302b90aae12682aa84fb092c13e427b849609ea111c20f0445089610782248457083c11542638492098a12fc24904bd0986124826084f3092c13c4431883210c221bc419086d1be63dc86f888a7106c2294313849e0c4a2bbc41f0aed0976124825c8473084411c423f842208fa11bc211046d4bee1ef87be88671064219437980ee0de295cc6c52571464e03b9192a5030934940528980e64a228b6c07b22d9462620c9188a5f313b421952f787960f141be52f58f2629ca979c24b04f206f409152f1804a19dc13e5183827e460a977c1a100494bb609f80a6a5d7050c05152e9820a0092973c06d04960b6c13e52e58bfe1472971c6a10b694b8609f80a2a5bf04fc92c5287803603928eac5fb10ef17fc28c48258d3a4a1a175c6330bd90b9e41283b711a221da13fc06d0496475436182e705d609fa96ec31503094b6e0369272908b21ec422528f85164a3a96cc0b101fd4b5e26084fc84ff09fc1b3c36707a14b5625e84fca5a71afc3cd51d1a3a21b628bec043094248e285ec6a921793e363128f8c86f3092c1bc917ca497492c36c52d18c1a16da967c2bf02010dbe125836f0d8e09ea966c639259712f428b52c9849609fc13e836722e91c7630e871ca4e7092c93948ad921e22b295ec41325791dde3bb861702b615da963d24d0f3509ce1218272a51f090c355928ea5031bc4940526384864a0c163926291131aa444452c5824e0242961c6a9087d458e1259162a58300ac0ee8092a57f046401252bd8b12110245cc58f0bf222e448188c0a2c70db48b152738d8e49ca471c7f511c61b62959c1f9256548be03c922ea577144c30b52b9883601e42d58452a56f001408048418eaa1b7a28fc7550a37146c303851e8fff08b40e1458d920e1ffa1adc05b039e053c1ad858d1082499a95ac1fb256700fc05452658d2e499221ac419009210d2958c0af02014abe2d085ea90df246c43783b6a55b07342f552758d7649d2955c7750f354aa69499282a54f4a8c04752a58d261bb43a487168cc3198421f52a38fea21ec449843d882610f2950c34f24cd4a7e0fd803f0149497e033925f24cd4a761259162a53707b40545299807e028a92fd25f10894a5e20c8434a52b10fc949c101100622328f4c60d0c0e16b2440c8811212019c8f452798d7a128c93c480d920e2032948c6630cc24a3e1a78272a50f10640249286a4c3016c9308092a51b12f428e40978486025a11dc23b23ed4a2e0a7819ca45f1aec20d8493245d4a2616d9196a47b104c1ad923d24ce49469288890a50f13d4219528589e6139c30b52758d2e49d2941c6ad087d4a0616a80b9055549fe0d88206a4bb016c92e527d8ebe1b721bbc37506ee0f4246bc90911ae199a93dc24b04fd49e634b86e0a4ef0cdc3c351e99116437a359d261011d025e35991e8812b1bb438b4001812a000404b527589121b6a939c36f04fd46460f79190a4cb10649325271a3861c4a937c7550dc549b640f882aa3a7474c440526b843e061a932c04d24c949a635e87690db9499e12186b504e5464e35e9192a4cb127c21a52639122494413852618fea497e43d889321bd497620986b10b0e110292dc2dd232d49660ff80aaa227002400c9112a4af4594445525580120054929c3370309494646288428fab1f5443f524f8d7e44fc926c67b0e69166e27a80e88b2f166c2cb8616a49746ec46e5249843e4832923c715238719ec3c045b58836122c8e145b38b6618142da52458eea1a8434252438bde11142f452418d42471291fc419222548f6358858d088148ee04987f3918a1fca91cc1f500d602a21c1c6c500de114a1c0c38107860e0a91bc03d02721e8a91ac6950dc1468e12091a2a467071c0e2800d02220292401c8fb100548c63408675245f)) (q (ReplayFast.packedGroup 6 0x1ac04b88f926422004030818d000640143ea8eca8007001421080611ef6104c03588f92642115412186b521be222c446889322ca200c4228ed3029a1ffc07f810300060b1c8d58ed7099a3b5476d89091db106360c6900309423ffa0c6c0610872104c03588f908aa090c35a90df111622344498803108a3b4c0c684a11d9a053496c418d831a3c9499748019002400424a90029003200404b806b0486017c48d84951d9e407a48dc05f0486409c3ff8ed09003200424a8ada900340742459018812f11540fa81f3204e400c997900d0d56017c3d3902b205a025c814891b058e1cf480e8271091620f44009018911f3c9c4e180050b7210842568f7f0f4a3e1c4478f849e4f10e47bf87a51e473e0c28d49c39eee0014245901f0f4a270c8114eab8eaa46f20a6d16500be090c11681c3038a48140a6834b04ea03ec3eb8f231d9a00e47554f23820200c47914ecf8ffe3b3a792c06b03e623e476880b101fe08b40e19205029a405c7924ed380d623e476980b101fe08b40e19205029a3c9c80bc0310fc13e0e7c380971f090da61b481c69f03018c9474f61881a3e223ffc4110162040401a887f0b1a1f4c07f814d0ffd3abe7ba928f1e952b6e25090169387408404b851a911f1b14955480191ba4c6a2f6c43f0e7a492a29fc8dd033f46ec86f418f8c3213da0c6d01d20063b4402f80b10252437c92f888d0696200c0e2822d01fd0016002806d248a4a82080c035261d025e3ba92d2800b0014994926e800b3bdc7b98f7b012e2b6c7b08101015604940c7818d02863de429f805d21be22344478803102217b407f8103000a02c4134819f0bd63aba2f6cf611ef6437c44688a91efe064c759851b0da614ec67884d10e9e3e0229fcb590b123dfc7b98f7d21be22342f688a90da618ec29f418f812e3d2a080cf6115b6025c7bd806f263202ac0548125004e010c01e803f0201063698b9315266904069828f4b00ba04040c68c13138a063c4e180b11d65063602e8f7f1ee606340c98eb31eee090c51380b12645040602e896f1ee63acc7c1933f01620b1c4008100a66b2c6c627819317b54c5e58d8c4f032a310a3edc7db02014c4e02192f98d2e10ca7b0cadb0bd63d82914c66923893d8e35c86e09ec33dec97c806f247a4c4a56dcadb24523d8c7b08097262e49be937851aa62f00f498b814324914c5e0ff9338a60f0f8c1134adb9dee48a47b18f61012e050c7bd851b10ee4c1456d930701f24cec6558cef0e5e14dc678531587fa08da983d33b182548a60378383247a48a40ff93071ee94c2605b80e6a45301bc91e838326293d8e7bd8f6324524c247bd524980da029a7b2c6b925553d8e7b28f631ec200f4218878b0c62179a7b2cf631ec200f47bd932524913d8e7b0803d262d3d867bd8097266a3d940ff93371ec23d8c28d86b7246a3e127b1ceb31ef64cd47b2809703fe4cdc7b08f77099e3d8a991d323261d3d8e7bd93210a3647548d48ad901323dd47bf8c4d25220a2c7b94f6180de0e0c91e924507023d847ba8f7f1ec63dca4e1c0ff13861f6a99bd22926133de422b8f76a45301bc91e8f7708da3dfa3edc8030fb53d967b293410d2a3e123eac035261e1aa43ea501b80da4a427b2d22903f23dec9908f65266a406c04b851b15b63dd404c9291266e3dca914d3352451405645488829ecb4cd41c190149ec70d3c1458c429ec33d8c7b087a71ec9405691481f9202948a67be93091e29406e914806f247a406c80c846d204d4d06994930c9d5f3abc2c48ed0a67f017c1218f151d663d2c0a78031267b02c43eb4adb95b64cee7bc8f7d0b123d2a99ad32d26694ce67b98f75266f4cdc1a78f4aa66f4cdc1458f7ea66f497c7bc53358086475494b843126671a7496a53319efe1eac7ba532fa01a409c1459002a65b010c98bc06f262d4cae3b486e2a65301bc91e53278d6e146a992c697252d4c3646c851aa617130405f513587f644d2982c63904711986267842485d719842124097a60a0bac0358097247a4c2c01e930d1ef50bae0358097247a4c2c021800d1ef648a40fa81c3038e0ff4175910aa6471f4c43f4097812e4c16035930b001a498a04bd3051ef64c2c0068043007a025c986c1f5013a4c34990cef702523aca986cadb10ee2b742dd8f7ca60b4c2c006806b24c64ae40f981f5202b4c1480a409780d6406c98692b9248a498c0f981f5201a025c813531fa2a64c6a986d30d203e11b480b501b88ee11ac80d531d8c6217b298dc6890db14c663608452a62f114c3349296a6174c2c03580a903e63dd298acf7f1efa1e947c353139efe11dc7be5015a01a40543d2900ea6234944933530f899e46aa986c46108ae406a985c06b015248e40f69305247a146c35b930b0dbe1d447c4530b9e2a3df434b93098af23dda975d2eb21bd4c1e7bf87a71f0d4c167be87ab1efd4c0e0a99262a60318143068518a5f33df422f8f78a5e7035c01252ed8c66442a924d249203a118481352eb9126211413852e18ea21b8a963d1a50c624b92950c51b25230b7493ec6c304f948a6914901d08ae4062914c46b08be405a04bd0030516025a784c6310f15025e7849027200640b402f9229012d498e0e181c707fa494e31c910aa4531aac02f8843112248a480e8461087d492623b845f203d49163648452a47b1aec229523381f6) (q (ReplayFast.packedGroup 6 0x4e743d753f1836216c2459c82711654fbe3c887c8a7db242c8a853eb864621949f4c9110f7d4f9e3698746a7cb447c3dd53e382f20d0a9f0c26906bd4f7e0af8226a7bb0bf43c9826906be21b448f9394a7b7154432e4cd78f26335a9ecc551243d4f5e31785e10cb14f5648e93d3a2064bea9e8c5fd06914f3e2f091a4a79b1c8c8a642218aee08829e5c6310cb14f26297918ca78f186c9dc53c5922a228c31e53c3a72a4f069de891ca77f0e4c3c993950baa4e7a9ded1030f7545368a687caa777227426c53b98f9e48829dbc63322294ed690982b490c30bf4134886110ba0b2a9d9c3f107e62fda9c7c3ff271d4ec62e08644a75f0fcc3e493ada1fe08ca9d5c16304354ea60c98ce4a74f24749d2d10322a14e8e2f984d8a1e71e4c87953a1a2761efa9cfc7b1273b1f9448f539b915e15ea9ccc61b260d4e5e3cc87c8a72b0fb43c987c8a7270bf44375385a70a135a9c8c16d04314e3e08792eca71b44ec3e4538b8d7a09ea9c4c7e512214e1e2e890d6a70b228441148bb9176248a43dc87b12294e0e351825ea70324443f287b4a6ff207c40a537d809609729bdc18b0f1a0dfa9bcc70b1de14dde34c825ea6eb186c8ab53738c3608a29b8c3f50742103a9b7c809105d4db602c84670d6a024c8e68440a6d707b4902536980820982994c49726514d9e0ed9029106e00029b2c04503091dde2fe8776844301140c3820f0442185a886c07122194d8e35a8270a6c321cc455858085db01cc176535f8d1600b43f887ef230e20f4041825b0a020f54150935aa6bb18dc8cc408181260204000535b8d560164280827305fa0fa4167885d10c14d668e793538a5e4d4a3a9c7530dbd4d5e47086d8a4d7127c94b5233824a473a4e1c07313851996022926b030e44c4979426f808e09820cdc7ef101a20f43f88243204a0d3c0a7866504de48cc0cd5355880a0f429a9c88108494d4624986e2a62f012c98b4d9f8d22367a9a7c637221549ae022926a8d4b1a940278260a69b012c351833d04c513ce279934b809210c29a4c487252d4d1e352804f086d4d1615583d08deb1bd41555343805e024a950c2db25414b16014805525894d0624c9296a67f167c2439244a6770cd413148e380521a9c096873d11c6024299cc6a5009e4a5a281c503266f16642ca8616a66b137c30b4ecb80923b2a998c1e1000117b635385ec92071a5c24d8902a65f013c8055323809a48fa481c049120521d626c88a110e94c7e2449296a577144495d53178d320cce1998262a61f1a5436d52e98d2210928edc6af0052049c8ed46618d22198296dc6ad25b54b763b5849b0dbd4b6e014812d239d4b663b586e2a5a71aec36f52bd86120dfa950c14105f14a3e3578270a4fb067c3f7526f8d2e127c37052698702310e1a78c42a4bf01ec96452558d5e016409591db858e02448ed8270a497129437151ab8d76124c370501da356407496451ab866209728bdc6c904f9417e0148127205b015494191cd011d1fde03680a88fa71f4c3fb80d496330d3c58c502b884a454c36c502980720c7412d502580c60d3c13950238d46098a76bced711bd408618483fb06fd407e2fd85b0a03b19a4130415d834a057280cc041201516d634b85b4a02f181432b500d833e20d229fc53f0db1402e34c8260a0031dac36f4fff808612740534f83a036146a7bcc04308613dde03581f301453d2e020825c9e4f1f8444984429e4b18d49464f23a30e0e3412d4edb80da028a76cc6350b593b5e8c3825a9dab01bc24b80a69da718e48cc4ed18086128c0534ecf82f20f94766c61d044d3b2e27684309d5f00ec34586d911be459421284c7246d367e01d92dd04b51406355828d04e113ee27d85ff0a0136768d484bd0bf6145a176c2ed0d8645ea56dc15325d248124e1c2ed24f9236e98f81008337053c0e8819a914b019495e400380063bda378c6f1111d200601a84cf05d51ffe42988608a77190443888c885d714ec45388a522ca46ec175451f82a6417a13fc309067d0016363827c8007000c0028f7b04fe147c3ff8f851f121a5493447ff80c2115496d8f870d6210fc445916500da3dfc3ff8f7d094207fc7bb810111f23aca28fc27f0872000c0028f750a3e12ac7be87a91e45147e7ba8f7f0f4e3e1c4e18f848813182c30a851884ff000c002880111b6147c6ce8d9f15b6409428d840904fd2b6e80587a7204640844e1c6c72555246e37a888f816a0aaa400c801111e3de246dc8db203e12ac80e48db892a125c813451f8a3e00123ffc7ff1efd223e00284971efd200600186cb0fff4cc43d292db1f0d1d262ed85c116cd147e24a8f7c831b0fe4929414d8d6e1a4c3a486dc8207187498340039dee001400184ab1efa3d840028003092e147c79187a92026146c34a91bc800700144478003020605347b98f7d1efe001425084551ef6437c449884511160184209818d024a4c847bb8f4b0ffe00f447c928f002a3dd446d8f84831b001425084551ef6437c44591651eee04040c681431d650636002845521be222c2508f77082606347ba8801007e028c92a8f8490033dec3ffd165267e3c5401c91ab098e3c5a3eac4cd23550636145925f072629520a6cf7300c2115486f8893108a3df40ff8eaf1efd040e0028103092a3de2081c88f1ef9025e80a853a8007223c00284551ef6) (ReplayFast.packedGroup 6 0x53aa6dac21504220b6c091475d83da028a1b8c75d06e235846cdc6bd119d0dc61b88d65050653126a1cd4305220a2c6c94d439b2e0a1c6d8475d86e235946bc829129890dc61b881ff1a86366c93991ad03fe182c0f9861124e616c430a869326521af436e814d0eb9366e1b881f303fe182c3088db51b361a4c24b8f63265136d66cd8db5095253626a1c06900da01bc6a18d9b9b3653166db8d5a9a87182c30a814d0a413506a6f8dea86e336dc6a082130422353403581c303820dc41b68d5b1b361d7c6a14db7808251326a1c6e30c16184424b84ab0b5935066a094f90c2a010c301803d007e350c27c87189a8705246a180aa9b6b1d7c3714da18ebe1a4c9694d43894e350c6ba4d41831618543018d41289a23dc6d080a911f236d4a7c8db709f21c5c109821529cd36de305861109461284a70848b0b5e092c6cd80029b6b084c10a867d0cfe00926d0c06f11ee35042044d9b9ac20a1c6bc4d41829235026a1cd3d0af235a26a0d4c50156028c25384a900da532c6a1944d1a82366c2bc8da1050e37fa6cdcd9b050e37726a0cd47050e35026a1cdb71b6a15e46a1533b8d464ceaa8ac87f057e20f413849ef8d3240024c8c991018e27ba41bc8372345544e55380d1158d535635094d4887f117421f55118ed6492aa87c03d014d5436948851caa17185430582150422048c1718516aa1318541078603042a03ac072804909ed000614a81d5000153ee16d8073252253eaa81c2850121536ea8194daaa0f1abc39e846d050e236aa82c36d04f1540e61480c7170d54063168232a9ff35841468d78a9fb1a1c14686d8a9f71854305917b0a2d53e63b18d8ea9ef0a1c7bd54f5815653ce24a8516a9e30f7c3e0517b80f645eaa77c47b0d160a4c47154ed8c5a4ff487f91a0a5b7118c96d475d8eba145aa75c6930dbd53a60eb858926d9539e33786710049531634e8043093a5312a5ed4bd1ad13756230846d1ba9539601f8186a9c7106c28b548982ce5222a70c213042a10640218024a9bf115c6ee54dd95b229d40688aaaa9b729ac54e80d11525536630a860b29af053428b47d782c21f5a9d7c62d275d3d8e7b185b0a9ab126421754d38d7a1b72a68cd6908ba35b2a67c0d11549531e24c94c6a52b018494a444180b61102a66c213041e012c0c054cb8426083c0c054c98d3a5312a63c4eb085d53162758432a983016c14794c0a9870a24a60c1e1012552fe339871a86a30d4461b43c784260f1c1e682110386072c0fb837c8103020412c54bd9ada116c6bc4097812e1092040c83b0fe60202414c62710514a2e2c2834b00ae073c94554bb8b3a0dfa695c41b0a4134a669584d1099a34a2695cd2b09a63762a5cc33504bd52de068821ca96b1c3c3888684a967155c21484b6837706d40dd8024a963106420e84f6a95f1894a078efd0c8143ee04381368e131c2437f90faa95b0ff431b81bd233152ae33a86690f0d52a61fe81a9046d08e631b81ab0471529e31b81ab233152961fe81b9046d526625e949909ed528ea4791610c815286a4791610c85527e322813311a7202c469549d811604daa4dc22b264613eaa4cc6a126464a5ca4bc0e30455525630686070b6120a611982bd9052190215bc2bd07560adaa49d0fd22020fcca2d82330e3e03c429052d18c6a4b4429054918a8a4a32a47c3db018e0872a46c4bd09fd1d368408e8908ba428204ac74d0129522e08684510a3552263e191c7290943ee87d86d8a90f4cdc28c54858ada16fc2bf5483921a0cfaa40c86528ad45ce34d91730e2951fe31a84510a4151461f29450a8fb01d4229547ba78a4672a3cc791283d22de9e988b6a873186c88c541787ba1c0c3de8911122621944299438995f1f3ca0b4ab995722b7c1788cae95730bdc1798ab8a847508c15954778d8e09eaa3ac2a1121d51ce1fb82f8a8e3094c1cb86d3081a403aa37c4510f1551b601f80a6a8d7150c32b546987c20e8c207546780e609e2a32c2a10e0a518e06882b8a1d31b4c8745461854209a4165545fa57249141be541ba8362442a2ec72328b70fcc31687caa8b32194190545787aa094c1cb8324a8ab131405f545381820acaa28c1790445513e295914ca89b1a7c130544b8e0650c43e0524d8cea4932a24c61b06911dee3bd8576a88f0db403b9178a88b0f84207490192024beaa21c7b1273a1f229ecc61b27b1510603b8278a87f1a7c12f485f9062217aa1ec2690591452e8a58320a877186c910519ba336450410c543984a60ad4a1bc3b5064150d63c98bf7276650ce39187c6a8630a84485891310ae214c3f382cb056a0a1c3a0542f90aa1fa410c542d8b9a18f2a15c0e122b150a62ea87b0a84f0a8415c5425897a13daa11c86510a10c8e1d78322a84316f43d8541f8ada16f42c8541d8c5e196a433c8671209506e457857ea8131314a04541984ee481a9f7c62927dd505e2a7865ca82b245c97d5413917616429ddd14d0e8617cc9dd88f2a8231c8c8c6540f8c4a4e5248cc56d0b7a1e442bf89190f914e3631583f30f224e3497d540d8aba186432b540b8e461f2aa04c109017d501e1848342a80b181c27e5403a2761ef29f8c78d27e1500634e9296a7ff1e340c58380a7fb18b49ca53fb8f624e243df53f990f613529fbc70109a94fae1ec93eaa7eb1b0c13d53f38c36089a3d7c7930f92)))) (q (q (ReplayFast.packedGroup 6 0x1f02aadc81f291d55660ba80248983183428b44bf897e13041555557854e0bbaaaac6030c2a542427e55539f9a3dec1438f8eaa9b089caa68228aaa3011c805554f80e649eaaa6c04501d124161148227008a1e8a40dc81b1209552e1348ef8aa933bdc7818293050e388ca9c8ef8aa8f0c341e855458832106c256554381f208caaa0c199045d239633686690f4120e64728838a9c71074a7154f7814612c2823d4f7208d54fe00d81c6aa7b1e047fc553b8e023fc2a9cc06d04f154de1da82caaa6b02e4155551b8e16546aa99c0cb026554c62a084faaa5f18ac119552d903e40a2a95c54125a954a61fe83d0aa4f06643158230aa4b1c04297911f2a41548e30684f6aa431c043e0551fa27a4504a47551d8e063fc2a8dc0cb05711cae395872d0d0954661f28226a9fb03c429194c38c6a1472a4dc0cb21f5066e30e949a80c7018c0cd53cd87e24f329a9c53526a51dde30687768f5f0fb43d750bd88ae42f2471c47b11c5200622b880086cb116c1b2455f8952157a700c6b51c01379e2308de6a9831aaca7e540b80b2530a040c467298100ce0198080a78718949e1525f8d92497a954c061255117b623085ec91b711b446d51db80be476a38ec00b0e394cce1f8940a9b8712f49994d419b86350221fc05b087d52261ec9488a82f0e5ca0b53e387ca4f8a9d5c3d727554b7634b92dc8cc300cc330436982b20da22cdc0490b350c1e12383068977105425d54b787b652daa73c62d29cd4e5e1f69396a9af18c4a6b52cf8c624b3aa8bc3df0439474630c91d0a5d300ec974536380ce4d8aa5cc6a32971511e0f79446a6d701ac9b5550d809a4d2299fc079267d231602288c4a0e30fe49765067a0e21e9c3d2906690fb083c43e54c78c72531a36fc6a10dbd4c4e2519312a48b01ec9224265809e0992a7dc3f3220243f4a7d54ff87f2529aa7dc62d29ce08c43c6818b0b6153ae2958642a86f50dc15954e787e61f22a6fc16529b30f7c10d53978c524e5aa6bc4bd0a861472a64c6190ab61952384c7050e11531e1ff8121047d531636285a308a54d9e3128640a6674ccc27c53158c461902975c1bd26294b3e30c85430ca94ade87e87cb0f8e17d41ab886ea54318ac0c98230a4e718cc938c7cf0cb5497631c92518222442a91dc6411dfa1f228f3c1a907fa0dea8e8c4bd0a8613f2705ce0b0a3946d630e8228a3631fac119516f8a8a4b52814c0c90439382e8fb80750a2d13c61a682c889cb1394278861686cb00bc35485d501261fbc8dd85bd08810d8e1b283af06c5140602c85009b3f461c6cf46df809a10da2afc6bd2492157c36f4e0780d6054c0f681c69c03229492890249bff1a6c9384deb8ca61f421e3c07925720f1a34ec69d298d379e03385ec878f167c1e34de3a3a209c26eec5410f1537565e080c71905373e6b48d7508b235b26e4c1911a99370e6ea8de708b637626cbc0671b2d36fe01d92e9098e49c26dcc03b0d2246d26dac01923cd368e6a581db247620ea6cbc6b525d5364e3ad92469aa31a449b34d4b8d2240a26a3cd4714b605945384d4782da059c5284d3b906a20340ce44f58d3a012427a84369a371a2421248cf890a5322349d16f0f810de6023944c86e335fc1bc8d1b1b361a4c6df8d9b0d260dc42068d008d271a4ca268d3b008e1d7c46786730e2e46e42a086e29a8b012ca264d3b809e513268dc75f1a361a4c36e8d378cea1e0268dc3711a350de66bf83711a6e0de434f94b91a7653fc68d4d3b9afe0de434f8d37297236c4a26804f009600249398e011a8a34ec6a54d459a761e946a34d3b8af2378a1bcc37929bd34cea7d80731a8934b60398db486f30dc46dc8d3b1b2600240398d3306f2049409395191a590de66d88d3706e236e41bc8d511a7637fc6c9807b1bd616242338da3005a075c02b92a69b2736c469b83711b720de46a88d3b1b4600b46ff81d700ae182c30892731c1616c46c98d970fde023c22a8467248a37aa6cbc58b03ae015c8dd858d101a49746f5917b253a0afc16d834b1a664adc0ce4d9386e236e469d820f024a36d46998127025634b46f984ef01d50de6109860b0c22084403b837906da458c2d681ca9a8b05046da4d3b8526356a69bc3711a6e345668a94c52a2d345668494d91a2934de1b88d051b62513402580470012009c02792911b261d949508cfd06e2341469b8d3b00aa35146ff8dcb1a5a377423981e10162049c047902d0fde37ac2c692cf22f5351614a8d451b8615e46e44d939a0a002494894e69a0b365c68a8d050516342269dcdcf052a381a69bcd3b052a34da680cd931a0234141418d089b6336c41b886150c1653ac8d8869329ad53ae30a8603289a011c02784f929d546c630a860b1b7253eca86860b0c2a46c46dc5519841e08540724dbf9b5a0a146df54eba9f21c62a6bd1ab29ad539e305861529f61472a65c04d299536e66dc94e71a293556022814a9a6734ec1498d329aa335541498d50a9bf0dc467e4db186e233f43b28db1249710346c74db1a496359414a8d789b2f537ca754d939b2e0a3c1448d929b2f36c41428d96aa2f372c1498d96a98b0a54a624db9aa2e36e41428da2aa2f0a341498d92a9d7372c1468db0a9cf34141438d00a9bf0a541448db8a9b30a4414a8d00a98b34541478da29a8335046f951ad836208127b1c75f0d7a) (ReplayFast.packedGroup 6 0x39400e801f042a02d405b83d10c0218243db87b90a8a14743968685296a1a8427b466787c234b4333812501821c9cabd83e90fc204bc713800b0012048c7124e2781821c9cabd83e90fc204bc092920d01ca004c712c2792c3209a4785828f1e0d1f86403881f100a4404aa195908e4f32941f682a48ccf0494ac9820b0cce03940bd833f05f634d4abd80f907d22fc4ac883df05420b9a333c0af1a6a55ec1f48256860b049469683e107860f9c1fa833f02f6483407280af04ae0a94181d57b2c3209a49c542a597fa563c936950084af564cad9820b1a6a3c34abd80f901ee0956120826917e2274cae483df0542095412b881d10de215c1818305054a0b2c3f087270ccd34d66528bfd2caa563a696c3e1024a094435182610d4a0cf400680090082011cb368d2d29fe103c10082f90eda1da43b181a909f609e469a925301e2587c69cd5fd1f4656041468e3a9a6b31a4b3a870b196534b609282f91c4a0494351826100160024091833d001a0104023966d065a1a9412883e11d4e3c3469a827d0ce60aac6964d35ac6e0df40d887750f363d9433982ab2c42341469a8d3907a134d66828e271a6a0f42b22cc2d018e2e2a713c28b0512389a712c1250d46098400580090246010402386a504a209e409282f92c323894753d6450df659d2712cf0d2af609a47858ea70ed63892b3acba718d2563c063882310a60adaabdd57b181a59ce40e967187e259be88095429e1f08bc40e4e2584d23c3c14a8e249e1b564c07c959117e20f7c41180c70542214c1594ea79d4e3c340968e24acdb0fd41fc8279041208040e585e30f0219d491a96192cd757f471d8f8b051a3e8ab22cc692b1e209c48b919d2c8a32cab34cb3f0baa07aab33c5f1115a15fab32c5691fad4eee29783f10e464eeab31d37f03d5598694e8520acbf069c982565d82ca086ab2cd6591949596e1438f8aac170944b055659967e1754b28565781f2585ab2ac81d2ca743f49fe41ad835a5062b28c7930f6150ce1f49432ac9f0fe4207564d87220e6c5a946c38d861cd2ad5c62d07e60c241be96370f1a062cad555f98d7257e43ce564b97a61c8c5d355e19c9e57847af564987be40a2b23c4470a3559162a284faac8732945fe94ed167d590625e9614ac7f09a47cc554b81f2552ab1ec6d30f5d56a61f9862d2b52516ab1dc79119c558e622d8e7cac6f0c241bd563597c22c84a768c48ac6714bc26c56318c7258be8cc8071221558b60519625007e088ab15c79327f558a648590fd272d589e108823b046d589601e80a2ac4717ec2ff8520ac431e34ad993af17c1587e5c58c5b2c3b4f4c48e95faac3701ac0e05619989256cc5f096178f264ebab0ac4452c2718d428b55d3807a0292732d5d31cc9130631a84c0ac231e7c7cb560f8d8e01cc13e4d2d9a5a34c41e8560d86a63c12b03c0692c0e028ab05c15f067d582603480a72c0f002c09156058a6a1b443a256038aee185a87cd51721f204bab00c62b07e64e5c0cc95a8abff57fc14782891ee557fe71c82831c6d57f6afe828b05123912afecf93052a38e2afdc3f127dd57e633686dcabef0a447c9432b86560f42afac30b07a157c60d495f123cd56f631c91992b7a442aaf9c2911ee557c61bf86c704fa01cc11b4d2d9a5a34baaf7c07300ee3bd2ae7d5cf241143fe1f790fe8f9b1e343e655ed87ea103a172c2e507a157ae4568814abd300340e355e780da0012af2c06d24f5410e1c88f8a9cdb410c73650ff8e46550c87f945aabc718a499955e1a45a3ddaaefc0890bba07aaaeec62d2341576e26887c0854b0a9439282caabb301dc96855d7a60216baaeac08701123142ae9ce5b050e3a7aae8c7930f8d0d7616483b506b9573e1858153067d5736429882eab972fc4aa18c68ab93523c5f855c787860c2cae2d209221556d638f95b4ab8749b4aa154338f2650ca1afc35f0f8d570631a9244a08754e482155bf873e46b2adec1a1241156ee294949c898313042d755b9888a12baadbc0f9045d55260af821aa71755249c58ef8ab6b03c4a4855b3986603e45f055b1888a146aacbd59718fd56be2f38208889b11342d955ad88461372ad5d4e72b5343fc118537ba9ce4dec11855a58c721cbcad255a7856609441a255a582425242ad1c24f06a9568662f952118ad567e0d594c6ab3b4504a8b54058bf65012ac5c2a12b15566e2918134845f08348808857045e21baaccc6352921565e9fe8bf0aa8718b4aa152b7a56e0b2a977c1a725dd565638182a10569564e5bc80f9174d44a6894882eab232fc4a478b78ab1f31a4a478ba6aaf755ec63f5209823a4822ac6c209040a01ac053558b85f621ba1afc3b505820d7aac4c3ef0465561e88187c0a57f047c95f411b87be505410d4115823604529fdc5d527f5525e0be9496ab0b17a47d0558384a20cfaa97c0f907de54baac0cefb28ce3e2aabfc853104555f68b48340aaf7523c5de5579a3ee00243d155778f020d02abad3d3105555ce03b827caae3085430a85170a3a1124091556f8f020d0aab6c17502fa0092ab5c6a30f0155a60dd9198aacf0f2c1de8340822b04540124d2b883a34aaab2d199224e071aab1c3410686012c1304a4d949a293c34255618e06322a37cc4c30df10d561858024845f0b241aa822eaabf523ca0ac827282955761ee948f2282)) (q (ReplayFast.packedGroup 6 0x1a7cab141e386a603d40cd86f107ca593c39681e301ea0f94b27840f17c22ff41e183f52ac630343348269071e09ec7c5435d87ba1efa0f1c0f507ca103c0f180f901ea0f94b2783f106a60a840cd86f10e5a0f0c1fa83412a860944415882f105a0f74427885d10da1ef4159835d1c4b03048ac41e381ea0f94b27819b0de20d4c396862d01ea0f94619808703c6103a3dec0cb0e160ada0f1c3c307ea0d0c652815f032246841c7882d0502078a396c0f507ca2cfc58883dd05420fc4aa1820d1056213c3ee951b05f62d841a0861d04a2514c8b746f1a7c60f0ca34419b83361bec07a872d0de20f94b278353054253d49c583dd121e306c30e87bd1222244c4578853057203042a2822b2352057c2108e24a7171bc40cd86fb06a60fc4aa1882b24db0f74ac347c390a6244c3e145f78ba6108c2bd85f709a912fe25f83d0833703d41f2926d0182593c1a980cb03364e2c60d419ba4da0d4c37880f5288a0f94b2780c12bda03e415083f12a8620bc95b88090c3a066a1aecc5706ba337a0cdd52b2baa566c0cd435381ea1bc41f2964f07e22fc407c95cb105620bc881885d05ce0fd43df95ab07560d4a1aec19104d20e3c1ae54458e5a0f94b2794f490bf04bc159885d10bd49b607a872d0de20f94b2794f524da2f841cd8faca4db53d493682a107e25114aa4430581f20c12aa4c0f907e259bcb0c8805010e04baa7ac3f116622c446e982a1288b550c07c83f5105e56ac42e8352a4db0fc45f88c2d01f2572c043926ca56f243c772ccdf29da306a6e9cb532cae2c42396c3e502f25144a3483c3067e1a8c13746f181ea31a495b872d0de20304065915919651cb61f2817928a251a41e18379067d1bc695b80f507ca593c1078b3f18661cb41cd96430612374c77286f107a14e2e30e916ea56f31a407a92b70c3a32cc9b7c70b1fe14ade07a83e52c9e4464396840ea4db4dbc0975253807e060287cc92310624a827a6d57f05713c36133837c9e17561c42c42a587e2215c95b40f581ea03de09282f881eb03dc7858aff07c22e9c5cd82a101ea049415283f9081e1db43b487571716243c1cd80871796451c71d8639097a53d2785c0f7174e2e6c15083f1054a0fe4a7f8bcf17164fbc31c8921222a442c42e8bbd01e250f2152c0f7174e0fc41f08b9b07ba0a8407a8b79041a550c415884f0fba546c17d8bcb068209442a282b3056a030437d86a509f503de07b82a489e301c40e042a5854a0f8410580f507be13c41f080f51e160c2478683429e1f0e6c04381ea9e1b057c08d4f0b966231fc434c39307be58aa1afc3e921fa21a41af886e8ccf0a8415942378316199c11b4e6d871e09a47364f0780d2028a781c04924191cb61fa964281ef0f8410580f501ee1cb4a7f8f0307b613c615084f105f60fc443780c707b6207442695492b4d3c0eb0e8c8e8e5b03d41f8872d054213c417d82a107b6082c437881d291d13c606383db06820d0c12884f12a913a9e75b8efb1cc347dc004920c9cbb133497442cf87e21c8c1674e258baa160a42fc285059109561fc910a83d30e6c0f440f5854a03d47128b9b2c962f4c1ee82a107e21c0c3de890b1226215c42987e7059e241c094874281eb0a9412a8e2510be39747308b9b054a0a844878bcb0a8a12f412a811d0c7203d457f81251716021c1cd87570ec638ec28b962525c613ea730c3f9288939765cd82a1121e2f2c1f883dd0c72524438f82cf10b2394688187be90bf0fe442f4e278c725242712c0f52abe2cc469ad2fb122a1fa4a6f4d2d8c72445242fc0f124a51f863ca856d0b7a06642c8435384ce0b2212ac2a507e20d4c12a83f50e5a0a84aaf83f116f20c16ad5954304ce0c12396cb9b2aea572a12ac2a507e255ec173872d04aa2de2396c3dd054256dc393c90b0f7d13c6abf82b2860720ac41787dd10ba13c2173d5cb1062248cacb40f5824a0be469683e105ce03d41fc94ff24a60a9418181a90ccd0c0e078879f28ce0c0c6168b8b1892316c06387991d8d0c0e207876924360c0c03f826918fe2ef406390f8854b2e9c07bd4152b1d03d669683e101ea0c241fa833f01ee03c4152866703da103c3b4921b0e4d199e18496372c1e0dfa152cbfd07e60a9207bc0f507ea0b9c69683e101ee0d4c333872787e230b45c58be12b86523a333c40f1dee3bec3b482911e050d4eac980f904ab5054ac840f7974e31a45fe958f07be0fcc316881d104e440448b8231233a1f0c0c58cb30df658dc2a284bd09fa45ec8ea40f59a5a0f8407b80f501e2519c393957b07d2095413483028177184c05d84c326890c1642f82c88607103cac08f730ed257da12bce5d1ca20a4473040f59a5a03d4181872681eb34d4abd83e901e903de69683e1024a0f0c1f3833f02f603dc07894670e4e55ec12a82692b023dccaff829100d207b40538f9302463d342a5875501760d4cb0a961084ab30b45c58be107ba0a84787948e81ef0f9c17380f50e4e55ec07b827928ee3becb0695ee81ef3a9477c82692c8903d6ac995b30416095c786957b01f203dc07a825484af2ff4079825685cf34b41f08125060a0fe4207876905ce0c24a5481a923ce01ccb1342e78182494c906817b007a0cfc90d82fb185a30cc5c58c492a2e0f7c15083e904160b9a182c12501d634b41f083050cce0c2419f817b241a) (q (ReplayFast.packedGroup 6 0xc4a188c31106f90c8617e8320a5cb17ec97254a7a94e1e7ab40c01b01cd59fe0b393eaacfb4e94415435f85fa0d7ab3dc81d2c2159e622284b4acef059c7905635876a0becb1a5675807a039ab37c701277559b63348734acd306548f75661861e0dfa1afc79306bd596e87e93eeacb351641db5655923a4fbab22c6bb0d091ffe87e933286330c7418c87ff0565589e1ea9626ac871dd4a55879cac7b21941db563b87e20fb4652436fa26e24543f4961085d30ba41b75627903a208c43788532c4d58d61be82670595589e1da8317056547be1f6879923de4e5a169c2d325ed0b46880887a859b0b441d882ccac4344dc89d93eeac3f1a5436e86750f05587639d87c0ac33209c48b9136abc3578489b561187ae05b410d560f82da4faab06c03f02fd57f6b2491412a41549e1f59526abef2ff4af6d3a727f957a640f821aabc324543f493aaabaf003400a80a2abab011c81155cbacb63e8aae4cfcb1c8604ac78055c781d63b22ae2c7932c75570eacb95e901d156de3c9939eab6714842228568ab4f00240c0559b8686012c1a05597802600240745593803e004407255918c5a0fcc1185501807a492243dc3f32a0102ee05d823d10f5563e1f29558ab0f11149685585a352010419f555982f21644a28487b87c221ec1ce80bb07f65562ac0c5d50ba22d6a5a9d653121521eeac083870746561443d8c7f19ce31245a9949787ba405636994970f7d21eeac083a32b0a0e1c80a87d107ba21ecb1a8387024a561c0c880872bc1561e5b4862d2c79561617980ba90f758ac58844dd89ba21ec8ce5581817655ee1f083f72ab354a42075549acc20bbaaa3c7191fe154a617987d0a9eb1cbca4854978baa4e02a2ac70b19f1514e34c86950689511622294158c6a575a9d6c2a728a94dfe3f38740a3ff0f7438187c3120d46bea2d83f30c5a4eb28d4c33f0d46098280acb3117e253b463f47338d3e1c52398c7310e661a12772c6730e2938e638f945a86b30fb431694e706b208c26e9c7b72a8d0ca6a0a9516817702ec1ce83289a73391471c82871c6d1bd62ff8421898a5532194c3e106510dbe05c86f486530ca405d812507460dbc1fc84211a7217ecb1782791dca53d409680c70196103417c8f991fae374c3b5861d1fd60a3462b4ee586520dbc1fc80bb074634e42fd91990842049420682f91c9e1cdc0558f7708aa01040218f891f7a152c7eb84cf0a7240543304d39884208a469c94f5018e374e57f8087171534e611483f90842049420682f91c9e02ac7698f7700863ef42a591a91fae47fc2678c8a88431034764436f81760e8c1b791af2c86031c0658dd31dca4564abd94ed16f10ca6060836f065217ec21080bb070e04941fc94532c5e442c13c840d1c9e3e64a7a83dd1a7218743d180471f120a14590962b189134e6a7a8125241a011c9bf8f89050a34e4624432981820dbc10880bb07f20ca4a8c817d02ea10346c8913105cd0ca609280c106de108405d83f928a61034727949701820dbc21080bb024a0fe4a29840d1c9e53d410894452a520ca47fc55299b2204941e880b501ca002413c8d391f3153d659880871859525e5a980871891514e769806b2c49511605d838718d22cfc65283dd2c550dbe05d83a32c8658646e99549181a1e4c134840d1ff60dbc7cc51ff818e47fa9bfcba718d22cfc619808702ca523c9bf9668a6f718741f29496a35f514c6344d3984d2557c5c5482d8eea1b943c04421874602ea1a9c8bb0b1d0d362b9861685cf18e489295c4846f20b414081e681eb0f94107861d1d9e21f438e80f483370d0c35191ae81eb5564a8c40bb83361f4411b82e70842066c3b687690eae03d41fc82a1121e0f74092834d295a0c241f2820f0c7244548cc962f221617a4b1680bb0a2e45eca2f837d096e111c3cd86a50eea0d021a6c3f107ca0d4c3cf834d19c61efc492d13b2bf50d361f2835307f218e4b17910b04f203c469c8799272e3e5c7d58d89124a0d3443c4d3984f20f9467a8c5b1d9e58b469c435387f253fc31b962f221609e4b1680f11a723124590879306a5108611b82e701ea0fc4210830907ca52b464786291232057c11185918d4609bc19f4421846e31fc3c98c2d072209a47d594771f1508de1738c6907ba10841fe94ad196e1efc31485bd0f2215b448588b5046e1642210cc6905ce0f7465287930f7e30cc48883910fca59647d594ff0f3d0b9e0cd82e70fa10c16078871f2b310b9e17383f5288a066c07a83e5024a4dec1f894f50eda1d5ca9483dd0542243c1828c1b08422f842ea84bd1c160e6c31a9584aa530fc41848bf1060a4adc1d587268843306c2ea87bf0c3a1514488822b235222bc0af84210b054dee1fa830918d22ff41ee8727256f18b41f9937a85cf511407a964307e20b9c95b83dd22b20304b218dd32a925864606964d2c554adeb218dd305424ada9bdd10121fa4deaa29c3f105cd511607a91190bfe17eca28819b024a1db43ab8e0a8d470cfc3518342a7c71e342db538b87fa0df2736c6392b8d1ef618495288e5b0d041e88251053e0ad21a9c39327f5066e092819b05f1078e3438de68337066c0f1835301ea0f94b2786f116222ff45f0827b010e0c247368c0c86a703d41f2964f03361bc41a981e3041a09ec17d83092c860a841f8954310560f743ee427b8682) (ReplayFast.packedGroup 6 0x144230fc42b0a96066c8f8863b07ca1da425a822922321e8cb2085e88857066c2a58769096210ac026804f07c21034b6945118c82231c4649101103e21ecb66419ba7861da43b1844500ea144c288841b0a9618ec20682f307c21014832917b0336483437c84b709f6490c30f95bd02465a8cab880b92c060f445bfd66b1ad634946c084d329b51be6222844700ea144c28886a516fe048cab880b90df2374c6da84270d42187cb6d834096ff144c20d95cf2331066e8bd83e1088a144c288854b0c76418c1089199296616e4921848703e2066c30f84fb008e095c5bf4a99a95e2a625bfc6250c82231c46490fd22064bec5bf95fb1711066eb6d819aa96752cc25b523b8c4a48ea9e1c3e50ed21d8c2a580f1081a0bcc832917b2dbe05e4aac8ecf28a2082418480c10f4616e402382572dc22a7454993c315315b8612b9577aaee52bc62256dfa2f601d420d863b2486173425b90051caa5b7c47180f50f455b7e1f2817d0092088a486c26112195b766e98780adb70c2cb014097899a1a3404b54b3801a52cc026804f0c3e580c19f56d994d634d452a5603879e0c34b0156d787ca568c1a18341049255b29ced39d0f695b5630e84f6921b46a44868344ada7520c1a253c38e164f0ab68c3f310515b3e1f782bc9fbb27e4063899e83c73f2c7ee8f911fb63f640f18fc0ad9b2a0453494b715155b2e0648b6cad93037c012415d86160572a5fc669297d572e72084751f61554eae58f74a07340e4aa9812d1a71418e0058009024540e6a6d80c901962df272bce57170a31340648a9a9dbf082410381730395399e8318e6720720a3476f56c7a13e42e42348e86ad8b3f6472188e3051a3e42b61cd291afd5b0636f8340ad7f4cdc2f34347807e0d1a825cefb1f3e04a475b4e19a096386475d81271c813866094812b1c315af603796af8082029a825ceff1d4a04b471142bd8c4e0af4118503b8196031c5ba50058d4a5a9425b4e57ad5e2a6a12bce57204e4014143829304ad409e72b82950516095a802ce53051a3ff272bce57200a0a0c1478256a00b40ec1428e689caf403c80282891cad400e0bd81732411397e2998525153939568138e55050e0a4c72f4e559caa0a348015027a04e3a44142904aad77176c2eb8b1aad731a843c048c391860d02471cebd1fb23f2c7ee8f911fb6390c343805911c55ad622986750aed5ace0b9817b257d5abeabb8c4c835706ac2f185aead2f01c4039963686ab44c41aa83d0acf70824100859f0bcd592e33a86690f014196124824f20c955de296949ea36b03848da50658d0619c4abb5059a206467282ac3e5041e19eca9a8dd29dbf40e48328edf20b2418c82a86af11b558ee1f78828ac4f272c8ce89b8abef14b462653e187d24f82ad0c60d0a4155be1a187750d471a8cab7553f802654faab0c3dd27f54f7600a8009030d1ffe3ff9426a06b0ff492e4861ad0e218481a8cd3187e2b2c928942b180a332c1788c9b0e461b4c63a945b0e0a4dfe9bf8920a06b4f7443083e32ac24944a1582f12d56568481a825317e2322c634862d2d5d56865f08c2d186618b41ea9333123a440cad05561ad0e5aca9eec86107c65a1c575942b2d2a5aac81ad4550e3240d2430d6b524a255844308cd3187e301465f83f305e231d464d872304d20a84b134861ad6a4944ab082f12cf658ecb4e96b927ba2ef45cd8ba72c960f5443053ddad6a4944ab082f127ba57dc65253dd87ae5ad4928956105e258ecb3d96b92d3a1c8cb4b862d2c76512c63f838927b95ae6b4e8c2d1866312417e966d123a50cab4bcbf110c23032b3dd63b2d3a2f4c6498cbb19ce0f5c15082fd10de59eaab0d6b52ac2334c61f8bb324a230141f982f118ea512c64d569387b65972a25c72307b6512aab0d6b524a25a74b4982f12d2e0e5cab056b78d4a50fc90c84faaac32f846168c3307e618b4ab0891d26655a5e1cb8c5ead275a4cb4b47ff8ffe2132b5ad68715d65ace5658aa1282e2ac2900d1bd0d6e4802b58c5c9032608dc95056af87b25ab6999913b2a41494631c83f924a15aae90c937d04450dd61ba9174a30b1dd43c186692309368e0178da2ac7b12f42a084f69b6b58f46da8684ad535a8c27856a782ee088ab52c04101455a8e00d8015024536d66da801f02455a8628a850f09591df63be8312a7230f5c9c8553784d20e44a9b93e0ad3f09e4a9c807704015a76105820d16f15a2eb4593ecad1b18740bb968c8f6750cc9ce87b2ac4f0b2c42e8921286555a68ac80c123fd0c6631b95688433082cb13831904315a6e3699524ad2f060cb4b8f20ad330fe4769554387e2550ab4bc16702da2bfab4acc5f04a6324a8b9c7031ff245cc7f85473a8e6103ab49c3a11f595a462a080aa90c30a84430568f81e256cab46c0e30449531e0de94c6ad170f641afd0fd06be17d49ca56898ae2185ab2fd2092cbe0092871c79121c55a1e05d96858f0a3fe2b36c2a107aa1f7287cc3f321f24fbaad9c6352b66530a936c70324d9453e8a786ed2cd9558615083dd109e1f7418b95949e1b20ac41787dd10ba0bec78682c8a8ab51543809560a8ab515464942e78c72083c898861d10fa12f489382e68f0f1a843c3561987ae5864814563d803a005c09154218f2a50821b0c38b06c14e4e1f49392863f58f418f55fd87be57f2b41c77f0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xac0ed8092ae1f575c0c2570d8f720b74361433380960cca6f5cdeb1c215c2e8dd843ea3971c046c04dd78ca6375a3a9c6b70ea5375e3b387d09a1f375c687845b1a1937a68e58d1308d237a2b84c14901555c1e30486130a4137b66f68ddf9bbe115c6fa4275908a09d2b82c1492d7945fe3db86c522fd52ee94e94bb24895c0e02b81d52685380e7018dd0ae0300bc3ea56ffa546024ab7ec5a12df555ae3db956aadf71edcb7cc6c70f354b0623a8ddaa4fb49f49605311a622478ab22c7b90f6e106cb2256f7808e5bd609d87a2ade71db46f54e038f56380a014c029025a0242b78c4d308494d0e23a93429baf11a423a8dd6addf1e446514a178f22285a70bce170f4e37426e3c7a71b8d37163d38dc4addb35ac22d8d6eadd75bac230846d1bad5bae6f4845b1bb5467e24a859f03ea467a68bcded1bbe117468b56af80da5aba349c52b0e021a4a572c7030e162b92b74c3e304451c3639d86e905621c326f1c6ab1bc55b9e69c8293051a3dca6aac03f1aa95b9630c9220adc717349b356e18e463e32b6fc53701f246c2b6cc3dd0e061a4a8d8c62723615b5e3138692abab18cc1fc9198866b0cd4aea4e018506380294dc06b007e4a6ab69c0690149540e0169502ad8b16148f15001895240028f1c6b523c55afe7ba8f8b050a38ea390c87f0e422352b4ad69519a55aee31386431dfa539ab3dd67b15be1494572567b8a6614b46765669a7ba51b2a87d0032a1d401e8038e591cd60a0c7315007acd20a3c1449006acd34044142903cac8f2da42e58b5c95b314c429b8ad8ac8300fc92455a7802a569ab1bc5db0c890c661fc8318ac0706441f582bcabef186c11555cfa2be4beaae5c2fd2cd157262a491a4899717342b68623285a231c46488ad220615ec3df87bb075a132c43955afa95a29caad5d45b1dfa1912ad0c3f327dd562631195778b821902a0dd41b22a14016802851aaae30fc491d47e18c561f82378c3a30de10d9602d8364810300b4040554187d65502a80c1432a01559e1f1964ea75b1a54a69411982324eb29adc28d26b54d7e146935e8faf10443eb543787aa50da6dfc69b1b7d521e31a9486a92718b4a4949198c522462175c45705d52b6e0388adaaab319bc370554f91924d9a7a9c6251ea61902a95c59f204d39ce739846d1d21538e881835ca967176c58252f186824c8c19f4e5f87b6087206fc0df252d144e2e585bb1451066e12592f082bb05cc0ae411d85ee04743ab876d1dbe4b9428d87690ec6066c72f863b081a0bcc20292430b7218ec88c8513097a5094aaa84872d7d144e075917b2cd6386428954998c4e190446390fd28b5517e07c963aa6f745048ce520d8f8224544519366a3ef01dc90251c381f2562276fc6090c261472461c6350b5d0aa636f956683371db43ab876903361034104817302f6081c72f811d0a36106c03c83e120ca009410a84c50a3a530c3048edf06120fd417983d128be45ec1549647096e4bdc35288c2a0ab1814ad0502780f2114a801c013001203920cdc75703352a66acb82288a2745ec289419b8b9a1db40cd45138a262a620cdc40d023a0c5428d87690336146c179917b2b92400a802d4c308a5400e7ec8e431f9659ac23d8a9a83371d8c39b82f322f6112480285cd03350cbe0f18e73065e3a42733c66908a51bd637a85189cbf18e408e82549caf134c75d4e5582ae060208ec75702392dfe20d8a5f8c12184c28b490d8bae176c52f48e388ea41fa3ded4af15511c7610887bc833739540cd461f929214944a241e383c6422c22e90a6865f116c73f41e388d211d483b419b9f96390c7ec847b0c3d05762b9815c823b18ec0cd811d065e15141d183e120ca238c0f184bd01e21d8c3b482f30e3a398427e91f12cf6057cb3585cd0c4a190446388c92202207c486887b04360f6c5ea48e3874653fc47195ae865f1db4197490d90f62daa289d5ab14fd0cbe08e819b0c760f841d1906527861d8c3b482f3080a1c740f185130b72081c104807111c6048c10a80b901d62dfcb3583d11cbe0cbc7e945138c76078c1d193c301e2144a476c1b12c6d238e31c94e32005144eb358e5f1cae572c7e641e3874644640bc967b23e1047608e876d0ed21d8c206819b0e6e0f8417984050e3a078cb3596ba83c70c540f185128e3b23b48e145138c7617bcb62920d008e3954b6c8fcb0a66187a0f1d555097a18ec2f7937b0e3a1874a4c90552daa52c4b6b91c3267201d472a81e2823b1db43b48763081a066c39b83e105e610142e6863b0bde144c8f8890501d6047483196a30302243433691c32d89047628991f1120a03ac31d85ef023a52ccb624513a0ca4f0c31d85ef22f6144c07596c48a2745ec03a820f0a2647dc0918e670452088c47180b9204e1804195451380ea144c20d8117233255b495c82230f46011c72a905b1cbf397cafb8a9aa9b7467454054b384fa19d48e153c3a31210bc3ec86a10689470e039827d28ce19a418487812ac540e634d91c30e3534de69b95629ed71a5434c83409daf18943214e6d8c4a51ea37cd15f0f7d187e7ec8e431fb63e447be8687298200b476b45118f2a3daa215c7931775066e3b1854b033647c4215861f241a1da425883e1096a16e4352841901e254ac206843720ca19a43508341061239b4aa782570a2240e4abb45118c4a) (ReplayFast.packedGroup 6 0x98c8a289ea949f0e5c7ba4a3d8e260c5417b97448e2725c44d4867d0cde293ca158713147a19bc34087811fd95da63e88ff0949f5d144ff8315149e19f433786810f061c543818fecaecf108c7d849a387c2268a99dd33b1fed5d9636b8e44aec71e0c7d45761872209a482051398f2244e4a7351a987c20e8ca3483c3235106ae31b81aa9de3028410449a386120e741a1498f934619f433780110832007c076871b131e4674385891521363bc445184cf0c895d7e184839d07ea0deabaed1610c89252629b8948aeb70fc47a957599b22363c89257579c9e0a147cc5753a74a2322a98c52d0c8518f677e863c8acb106c20c85652a615d3e30c854323495d1ea2d8932ae6b288c51a867d0cde107420f87130e0235fc7088616ae67032c760573192e22672b8dd06f21ca1eac86e4a05ae36290c3858a04ae371c0438189faa69f0fe49a755b78ba256daae7c61b0cb156de20d8fc108aa19dc33786e108323f6422d8fb2aab319dcaac41e383c6119c23e847320f1293622c84651ce928f633e86770cde1a04526870114793b6620d841f1db1472e2388e809b9f56dc9ca4d698cde1a043c049af8cde19dc20d84192e6124be1ff910a8b1325c433e866f083610646b48dcf2396573c2c4971b0c32193c30d8713134612bc4d787011f6e3f3c267852f1d8224bc09c91d4ae3735a4ae7866f0d025c6cba587811b0d5c6e6e791a48b1316244ce861b0cfa19dc20d841d083e18c430b971b14bd573e33786812a79472e33786810f9e54f26e7c54f0a9216244b88d69133a186c20e841f1b9e421631886169b9f15242c48a350cfa19bc2a18a230e26472a6b4c66f0d021e046c24589883610642c44971883610644b895cf0b1335a484285891b9e35b422b9732a10b106c6b7845b08ae5d546bd4589a10a35a420e841f2e6a1624324864f0c2d162620d97532eaa1622b9ac41d083e192c3288616a10b35a420d8fc92e9e1164b998fe29ad3421420d84191ad63ef47d78d6908be5d2c7d955cf92e2106c20c97352eaa5d1c7d78fb508ca5d5cae78644aeaf5d1c20c841b1f5e25c4b9a97551f6a11a471e8fb106de0524ba2574792e25d5cb9a84592eb24f4c46486452e8d5d664b897352eaa5d5c22d845d1c8a05247e657578cde1a043c0841b1f895d5622a86770cde106cbab8fbf2eaa3f22babd75708ba5d647eb8e4f0cde19dc800575988aa19dc33787690db55d5e22a86770cde10647de8fb12eab1d9c36d575388d6115c7e0573592e25d44ba787692e695d4620d84192ea23ebc2308fb4aea3115c2368fc2ae6b5cd44b8574f883610647de84571f915d360b28f18ae6b115433b866f0db558e623a9638945f28bca6c537ba6f652da476c39f11d95b7e36a808b0e8a04d438f80f11a554e169c29648a7630fbcb6f4a47a7f253c24b8ca4712e219bc34087811fa525c64bb93b106de5d142a68970a763291c9d89733ae6a35c46b9974b1fad4ec69d88a472e9a5ccc7e586511fc55d369d897331aee35d43189124aa6302842574977a762291c4bb97330c8925deba6897712e21064464881f2206545ca7880c10df654c2ba6d3b12e9a232440f91032a2e134ca78574d948e3b5ab98c54d29631b742564977948e25c4ae78976a70b03249c249778c8618844bb53b1948e4214b9894b092ef106c20f86450c864ec42ed8627147225dc0d589caae634bec48a88a31dad421684297310832192c3288d6b1ad24492a58ca4712e25d1c2a690858cde1a0420c87812109427684286532139291e52394b0ae97193c3249124a283106c20e8639228152c633786810f0210647dc514182221462523d14112e24f4c46488ff29625d2c2dc8d35148e178c9b3897c948f5d2c2dc8523083610649b3974d148e12c436587910f5952c6ba585230bca52c469a8976ae97148c20d8419095a5d2c340866f0f021064ba797330ed24382ba7c76921395d361b78d352e8a02844be574b8a465d2620c841b095a19dc33786dcae8f0dbcba254b18c3252c2ba2c95301762852ba1c4d11f6d5d06312973fab9e5ceab9ec52b0a5a292c4ac85c30142260ab9dc5cd0c815cde2e085db147225e429680a112995ca6499852d1395450626784cd2b3928be8a094f092e325c4337868108321e0408d97291fbd25c64b885850cee19bc34087810f361e447fb49718b725cdc5148971145e5ce6ae78640ae6f18a4514973712e3178469a8970ae6b194c6c79734ae6f189451757358ca6191c3268d91224952c620e8419296213e437d80c12b3b5674a7857338af2046ab98c4191f7955162ab954486d712a496c436786d60d9a58bcb8102ca2c5ab97c06d25655cb602a812b08f60242b78c0572de15c9e34586d8ade300b40ea828f0125529e05881272551446e1ee911a9ea34edca53458b8d1a5bc22c4d7271fb23f2c2308fc08b0f161c7a8858b1f8d161e2c485871eb95cae78e97298af23ee2b93d7271f9a11947df572788ee117c7e1488188ae220472e572589461a5c46c4cf399e6317c3688c5099e71b4c36b8cf2ae475bcc6c8572183fe02a23aec06b0eb95c7e14680591bc55c162489704ae3b01840948800ae371cd4b8cc2e30a315c5e03092c2a2a71f548a986a90e7e4c6ab78c0352de1381e1a585851c0d5c5646e91bb2e2555aeab58d86ae271aa421f571180b6)) (q (ReplayFast.packedGroup 6 0x24960d5841b083a145cb0a851b0c72252408989cb137a274449296269397106c0d5851b01e2272c2dc85892da2098a4a4c41b0356146c20e85170c721624131867d0cee19bc34089489397106c2c48263035619f433b866f083a1a0428b851b0c72272c4a4c94905e636d24e5c1ab0836146c20c813f095d258e0d5841b12c6297a4bbc75f2a89258e2c489cb12c656dc13189770a4615044fb8a350c4a5b624bbc589139619f43378715140a25da4e5c54b0a8a258cadb89f70cfa19bc38d8a230e1627ea4bbc7d11c21258e304860112c625dc6eb975892ef25dc4e589630c02107420c814113ba290c27f89e92b25290e33e866f0eca1c524f4c60122ae13bc6c049dd92c625dc2a089cb12c6050420e841912ee180437d84ff2b260f0400c89dd253e089a4eec41912ee258c20d8a4313ee1c0c2a28a3492ef16244b189dd13961dac4f4860122ae25da505ca230e1627da4bbc9dd0a96098c687897693f71db470849e98022007c09e80e893bb19f4337871b140a37aa4e5c609035634aa4b1c1ab16fd24f6230847b1cdd24be89d919c8acb15b40b3941a8a33004433782611ef610642868519056227ec2699045050e420228ccedd050e3b9a286c9e90e1627720d5c1ab0b12098a0d5c1ab1a8214343ab8fd6835735040d59141125e1c7c28c85651446272cadb83f30b723d4a2b2c50d0a321cbc3128d410e3e106c29289c72766516c7a989230b7220c44518233046203c40c594152b1228a228cc1ab0a1a1c7c3978519137a0fc47a985b90aca176c4b14519835618946a0850d0e3e106c20e945b07e6248c418823301e2146431a8f530b7215944a941ab8c4a3504286871f0836006420e801f14161cbc49e83f10f96248c45181ab0246146431a9589129906ae38f862514161434497872f127a0fc43e58923114635049b3861f083600640088419083e16e425780a303565cda505c52d125e14343978a0b0e3e18941f887cb124620c4aa197290c72187c6a083f92332143420d8019002210643aa84b1095a07d4051461f8c3e14b42998a229aaf14b47eb4d418eb21432525d75d275524be312892f0e3e3e343218995874e1be2497c41d0832148c52596d51329043e087892e932b143438f89710b9a1cbcbad89949a2f500ca2d4a4b8e9e143251cc4cf099a3b02189c41d08320c4a4f5d07321ea1e9c87649d98cfa19bc38a49b3940a3f3a4bbc977133926a633b866f083600640088419136525667d88e571f9d143633e86770a1a107420d89eb0a3218c413189a90e6a28e44ec83f312b216e438f8f5293d727ac28686770cfa1cd4337841d0832044ca5889ae935319dc33e87350a1a106c20e8a4b1a2e27ac33b867d0e6a143451c89590b721c7c13185370c4a26a4ad58419083a187427c80c12daa1bec6a089b911e6213c8a683b1074e0ae24d4c645118e43f4a2d89a89a83107420c96d50df61d0a68bc9eb0cee19f439a850d12b21c7c51c85b90cee19bc20d84191a2e355c499945b0c5a247c491915b1146190413186310c3217842f2894d0db625143c8856d1a821b442c78ddf2249355e51c841b083a044c28c86350c62098c2dc8d569a2f28e42dc841b083a345c08985190c6a18c41318d57a932274445e8efd2629345e499945b124620c4499841b083a345c31a851901e221ea68bc92b126619dc01180190d021e6c4a681c30f22064c6ab8f711ab25d2c3e849eb8cee19f439a850d083610744f58a4b8c625c624c1c9d9130643e45254a178f26285a4f5c50d0cee19f439a87d104c60bc44a48fd6931f25c44c749b38dba53da286c9590a1a26cc2a485430c9a194cb9a89eb224a19dc33786db1a1f106c20c96ed1af527ae33b866f08361064a5e9001083610644f54a439a1e345a4d9c6770cfa1cd411e82632a5a143429189590b721c7c4d98a430c8926ce2918541047a098c2dc8645118e233487e88090fce5d1cabb823d08361074a4989d92dbe26caabbc41b083a524c4e3552d8cfa19dc17887349487231c46490fd2206516cb134a398836107431c81210a31256638f867d0cee1cd44ac8a43047a1624131841b083a1064a9686252cc6248c41888a3147219043218523129212bc089973d0c6a146251cc58904c6189420d841f13960fcc118818b118655dc51c56638b12098c20f86250f8a516c3c69225117a2742a96c67d0cde107420c854129631c54b6a4a43847a56dc51a89c728b62474881911b13ed2566adb89592e6219dc337841b08321504a5849af8cfa19bc20c95930e2a13ea4acc67d0cee1cd411e858904c61c7cb3189af129219f433b8735047a1c7c3128f8d0c860e9c1f988c912662624a9689ca929325244ac852d1485598e2c482632b6e28d44e38a2307e614ac7c643138c3a0c4a4a4c52b12915346ba8841b08323ec47df845b1f99257e4b8895e95b359ec2958ad8947b106c20c8a3d0e9a116c8a2c4691ce128f620d841920ea58e48504a15acba0594b3145e78bce56da4ffc5e91fc527aea688cfc935325c44c4497d841e18748924979873a103a4a9c5db0b8225e2389d611116615fa189c0e109f1098e51e9145142a25c44d483e3041e1c4c33e866f004600640088681003e0bdc179840d0802254c15589ff04c627ac1298d5d07a20c4c9b8897d0146021c71b5145947a2854337801113fe) (q (ReplayFast.packedGroup 6 0x18241e483cf12ee265495c952b0b3e0df433486c10a3a467c4c4950d067e25f44e88c3706a230f423d87991bf526564bb83c9079e0dec8bf899512fa26f46fd846d1bc926f64de846d1b8d26f64be8dc4932b25dc1e483cf06f645fc70b44fda80213f24bbc3cf1bd21b2c4bb924100860f2491c837b1c2e1edc914879c9293189491d89950c811f163e2898f12c6282c4f2860907920f3c6b18d67221625245ed892307e618b44188231031626f24a4c98f12c6282c4f287c50c120f246b18d6722162524a738bda8f8b263c4b18a0b13ca27a42dc956b144628a462886250c82231c87e8d6319fe35746b380590d16252491d95710f8a0e9c6f18739241928a64c789631416279407889e90c120f246b18d6712924ebc6c68bdb1ea24abc8cc4a2380d2263c4b18a0b13ca27a409f929f2ad60f3c1e0833f1aba359c69f831d1871285e03285ec9417288c4c789e9142e0f241e78a2900da406c505970703ea460a514c98f146a28a46c8896313d228f44e88a432dfa385a521d56b079e0f0419f82011a9e2d0c67f81cf1a7d28f6ab583cf07820cfc50b86cb0f6e5bcc3c1897d147928d65148d91131e258c4f48a170d9655ac3db83c1079e271c51a834126465bcc3c08a3d8d36486cab58d6f1aba33fc6b58d731b0200b48a94a358f0a361a514ca231b22263c4b189e9142e1b2c51496f31bd128a61e483cf00da282c0fa917d2e1225da511c98f13d2285c16e82db2e0d285e1e783c90d9254aca5d4a0b800a0dfc13c4a05805a015c04949fd82a607b401f8d9e93f70a541b249f7a276539a4f2d56b13ee27946cc49f7aad60a441458d9493d3258c4c78d770f56359a4f2c291050e36ca4eed56b1ba236ac1418dbc93b32764638870118ed2766385870319990d4668f956b1a06342c1e483cf1a0e0df4141835092c735ec4b18d8693a355ac6a48daa93970f745f649c780da4ad24dec37b188526e633091d3005126ce02c9502935f194c2f749a985b654124cec2c700be378a4c7c40d1b2126264c4847b08da34324c4d2c11a25260e0a1925892fb1edcb5c4977add637b227ec4fd086125c63a5914e92d355ac6ae4145828a574a4b1c7b70d2a1e024afc6c92a55254e01f806b03da02924a6c6690f3525261e483cf0f1a0df48db494582ae449c1dc822692730f7c068919a92670f2c1de833e925702c495440d980220364b64492580220374979417f8022355401280d702fd227e0b38b168eb7003491543118eea0c4238dcb472b122d22340c5c1247519f6457889e821f18dc0874677851e368a337c6010c12196a20ec3f5083918f61ce90be8c431894999461f8bb6292a2f3c5370b530fc4b7045899f2e3fcc1638f048a331894a9845138bb652ba27bc63d281d107e1ee86f90c8510761ce92bc883717347ef441987e64a82189ce65050a0a4c8274263aeae3e220cdd55b11910046008819b1ad21db47fc41ab818e3b220cdc5891ad21f447fc41138fa2559a00fc78113d5006631293cc8023004417b819a8023004400f80190cee19bc20d8419022626bc30e83e3044e5d240fd86dd0961044e0d584190032106c08995931b39044e00f80110b12098c00c841d083218741f196d52232044c113426191465622089c66f0d021e2420d84190b9a3fe47ef875b03f612c2076d3bd119100462c48263002200644b4801f0356106c20e9615259a146c4fe89b901e2170cb6840118356106c8f884190032509437d801f0022162413180ed12ee16e41ee920c81db06ac20d8019083a4b3400f961513050046008895f0022006439b81130182007c2c48263062624ac29b81ab08361074b0a851b12a603c4a4f40118032007c2c482630356106c20e80110a6e03b41899615259a253487c893281db006439b8113003e26bc06081ab0836106413080ed095d09862c482630356106c2dc92cd0a3603c41308e5f2da22622130c81f2a9d004639b801f1352006439b8113003e115426381ab0cde106c00884191f623efc7e8841f04c23dea20fd2e910fe46ec941813b1dfd007e00f819b803219f4337841d0832066c38a84f6833706ac20d91f0822710644ec84fa803f0bdc00f40ed8272146a00fc0ed003206ac20d80110832007c0728d9c81db00644b1897d0c42107420c96d50df60c4c07695b70b72162413181130a665d54a68411392720f743f187c081db1624131801912c6107420c89f70c4a0f744b8899d2daa25f437d87c1122a228c20d841f0c8216e42898ed90b52230a011c5db0c8100662c4826301da008c30f8677003210740d5900501e2106c28b8635022645042f393b3138e28a42e08828804703b4aac867d0cde1c6c28c80ed0836106485190832186116c492841b21461064841845b0cde008c00c8011003e0bc40cd8261208e2792492ca2313ee004400f80e91dd2251228cc51901da00640088a0514160bdc0538a3c8a335564076c67d0cde03b438b89251365143631294a281db0bdc492867d0cde006438d898f01da12ac80c8f7b0a320bcc3b49197219e412483082830a19146600c8011014619dc337841b0d023ddc1d083a30f3a1e0c2d98a1721a103b633e866f0e36004400f894901da249401180190d020bcc0cd85190f0243324c7c9490b12098c20d8419095e12c42dc8769131d252600f82f707c606ac20d91f12a99) (ReplayFast.packedGroup 6 0x3b5406580c11dd245644f34ed592b6276a6adc0f91df5267e6ad82b11afd256e06081250496003c00b824912b657fc4cf80a328a23b5277ec2531f093b5633886830f12361e1078d8712cf0fd41f1913092b7259c33f8671049609244ad8f752aa60ac47d2875f0e29256e1d0895a92e753e4aaa495b81960494007801701460fd4203895b010e33fc67e913092b703044ad915912e5259e092800f002e3b5477e83a10146259c0438cff19fa0fd46ce4efd81820494338824b001e005c34182492d7e3bf405194512ec53b56092824b001e005c12782491daa5afc8f380a29dab0ff4a56867904961a0c1278ed503521e6c1c24ed58422049400780170146259c0438cff1b3b101c898499f933e263406489f9024a003c00b8249049657fc05380c11daa049400780170492092caff80a701820a0c1488d9d1f25267e06580c7133e049400780170492092caff80a701823bfc76acf7305163dfc6ceced51da212a46ce84fa9dff003c00b8249049657fc05380c105060a441588f931f2a3b5476884a91b3b05346ce4efd81820494125800f002e092400e95532d7e3b5476880a71f3612a48258f9f0246133c1718d9d1fb93ba64ed80c71315256e4ad80c712cd0d8617e83609dcf1e4c56a4e6fa0de1ea486e4ae595ca2ab43808ab29c2302ec56e4ddd81762a826e2ca4d1cdd039e009800901cd366631a84451bb93656184941886870c241cf83429ae73eac7d087a51f4535be2a392d4981f064c2e182bc8f8b0444982433d8e3e146a07bd4150a36062c38f95a880070f8c07b8c0f067a000c56b83f30f8a339c30d82270aa2057c9e7891919c91f1631d87c499831a548b44003867a03dc60783e307e6000c673861b044e057c48c8ce50bc218bcba78d6e800703dc607862d2e7603dc607862d07e60cf41f188c7119a440487e880910f608c4a73945b01e2062c640878d0e3e312c6ca8ce11d9e12f46b98cc12d56148c09582532986000c71b4d9581963714add8ce52b0e336a6b9cc4b19020cf41f18ecf22b23304b5580c104a652747bd854119b50cf619e861b0f8b1f446ca433d96aa03dc607833d19ce1f146b98ca707de176c41482bd01e2062c91d8f530f1a1c7c16393a925a245b49218f909ae70bc456b47c581ee303c5aa833d19ce38445aa833d19ce0f8c113815f2c6e232c14085db1e1e312a19ec3e3044e2d546ca80f7181e35cc56b90f919ca366432985d51ad63f7c19e8337105a592c7be8fa11fc20e6c3d38fd9243a4c3c2478fb309523f043e28e429b3318bc1f1822701ee303c32b85df1b3232041ae8deb9a1a242a6ccccdb19c21f6429497669ae703dc60783f307c6089c0af942b19c232048ce890b122243f445793ef19ca0d242ea85df1ae6160a6cacdeb1b2a2d541d196849b2b0f8c6ca8ce70c364dd411393d915ae37a431886590cb6152466d80891c9e565c94f4d95839a18ec6ca8d9915ae3f5c2a68cdb0bb23b762f78fe29b3303dc60786271b2a58dc4658281118e43f488081cd1bd60e1c1f1820f024a0fcc43d945b29ce4a8411880f10e3e1e34672818b25a23664228844519c2336c1a8861d097a17640449337298607ac74a815f028a08aa6cac0f7181e365456b8e118a5a38446704d958a4603dc6078627285633842928cdb1b2a440476cc8c70045365607b8c0f05e2329c1f7942b19c2189c11992a1046203c4672818b088a50542dc8d950c81395e82c88c89c2f234c09a4e11897a0fcc31385230a66336c7088233254203c46728635088a1e2a708c627220220c4463892328b61c7cb0a8ce50b8619026fdd67d2a8537b62e783dd0e1648326f5c3e328e650ac6708c810e324dba6f4c6310a86196a07bcde9047a03da6f1c3e30c364dcc6f182269bd3494456b4de58b864c526f1d5d51a9e41c26efc6272385375e1fc82e68fc718943f191509b8f11144614dc58a5a36ce3158643118e368e87e95a09b332b5c312852d0c8636564649103233a32026b9c42319b535be6408ce1024a186ca3a919d194e242c11e90fd181e516c38f937507c60fdcaa680b5016e2414aa44d6b8baa35a63c28fde846f08dc118471382da1c4a6aec46f137135661b695388813542c2044d55813e026c0124d4f816601140084d4988e64cc26a0d10b077208a269fc1cf140934ae37686c10d09347e7ea8f0502563932687c4fb04ca3dea686c62d1a05342e40e890b1a0f545ca7880c10df64742681c3f3220243f443d87cb01e21c7ca6b4c438c32157432d47a38d121a9c39c84d3205504f609e87a280230044886431980220c625bfc0112b452c5e00896b286ab00441aa4adb802255b2521c0112cbd28f600892ee8e63004439840f5802203d2395c0110e5528d600895bc9453004495f4a238022482208ac011022906ee00881ba94170044a5a4665802219924f4c01115b51a160088684804b004401249d188de39724dec6ab00b20a3c01689bd04e627441c9809293a31a2c79187f0937b0164345828f005a20fc42191870fe6096c1cc8092936701649af89b2932b1f44b4349898256473a4bec04b201525de35a806726a642f4b93496383ee1264a6a85eb09d2137c2cb47c580b6117434886b1005a1f14049839904b65c2c41a47c5ae161fba28fc1f10a3d0d466c8898f12c627a450587c52de62794ab586130782)))) (q (q (ReplayFast.packedGroup 6 0x393402186b28ea711540158fe9050e099c02c846908f63f1c7ea888900921424763869d106a20f43a982708d3b16d412c869c9113233c7f7888905623b2c763488980563fa41438f1f006e099c0418835107a09c428487538a161622359c45503fe02a4b84806f1faa11847e346ad8d561a9c7cb8ff300f64a42347c8892e21013e027933a8b6b3f84015921d1fd102b60568ff68b37437c7cb44f5a5c63fda11ac4f51d8d00ae11a802b2a22166c993926e8b371a5c8d5455f88c62622015c2351e0a1a5c78f8fe1005639342da804309464c4c46c8fc71fe6104c03086ad00fa240c2af81491d8e3e5c05380310162090c0358f5d0b0e053c793407d8b6a1a5c251930c80573f8411a8f1f0056077403e8f050d2e166c3b5890309361d4c93a8ec71fe63f1c233905e8b373c1403f8fd51a3e11e40a58fc724ea1da47fd414b80aa023c3f791bb21be40b47cb925b1fe501f678f8fe103ba00ac11a8f0500aa01fc03e8f5d00f201dc7e38f9708ce052c68f86b282971a5c481849b0ea63b1c82f8ff280fb3c7c7f081dd005608d403f818b040601fc7f0814b1f0e0edc7cb807d050a1aec2448b1b25ba11e47ea43b79e0a015403f86bd00f64b747e385871a3e119c953414b80fe3f8478295511d8e049c2cd807d0b66161c35e8a6325ba052a11ac235001201cc7cb83b720163e1a11ac235265e3e1a2cdc489267108d678f823525123e5a27ac4f51fdd08d61b08e4d050a166c7e384890a2a142c7f98fd5046a04ec763868f1b423fba2cdc3611c9a00dc1fe8fd5118a26cc233859a93670a1493048c583ba166ea888fe087fb1ad41b08e4d050a08d42319232876f0d847268285005a1a5c004807100ea3d747e394e924d63f820cfc19f1f8d08d61398fe906c23934142802d00b21a5c6c683b70b36122424f8fc71fc253a47ae89b31e3e01340a983fd0b0a4c448f1936d0696224c0e691790fea08d40148ec7118a10dc173818087fb09cc7f483611c9a0a14016859b09123f1c24f8fe129d23d741db89b31e3e054c02c8d8b1b1a3b443f7802901263b1c0e691cf118a48140e383fd22613b461398fe906c239342cd84891f8e0edc0cf49b384e63fa41b08e4d050a3f8402c927c8b3709cc7f483611c9a0a141db8697153604b421a8ec6876f1a5c23184791f8e46ac7f0436180d204fc768427393663b1c059813b0b363fbc39f82731c9a0d8423b92be86c301a409d8049050e1aac34586d911ba067c7e382af8916029a139c9b31d8e04ec059859b1fde1cfc14386ab0d1603c46c48d8b00b200b423d89bd29825c7c7d588df11ba238415f9187107a1fcc041825b04e6024c15782ad05fa0fa41db935b10da379c1b08fc7031601d4200823a936703c46c492c11c9a016423d812d29de26ca960c069027e4b042509228a59b10347fd52c18086029a95fcfe1257b49047fb52af9fe64aa62848fd49c0f14247f9469d8d3a3fba19dc6b500ce27f441f888b04e6381c8f1432d8d023fdca5c938306760cb47d5958525430a547264539899a1cf4353846d0a721f54974803911533e1c78f8681a69a3fda29cc6e910fe220c8dd88e9115210ec394853907e21a02811cfab05223e1c0208ff7269a408c19d832d2b0948ae0368041203948a67f0921d8f5648267fd840d1f55479e4dc86771d8e474e6a78f1ea39f07740eb8f1f1a9e3d728dbc16d0afd137638584dc90830e843cf4839801a00240e346b78d6e1a64420468f89a21a3c12c88390e19467e38f90d0a3370fc4a25512382da448a526c4671499460e14a9702a2ff11b4b1c47778716572a302c6050eed1d7601f875c8c7b0fd431e51538956271a8a6c4612e2d2efe0018bbe9b4f55ac6d34dabaad636aa6d2d56b1b4936beab58dae84330f6c10c430387d20c0a117c3e9045d4506b179564a25701649af512787d254da1d7c3af2c691f5e01c87d6a24b54fcae1510d879a5b6a879c3dd2a3543a61ee95949aa30a3c6a847778c221dda80ed56b2039434625e85472985433e31a94f4a19b0c3c0d19206941b19c4341953c8043281c4dd80170042072c50681991ebd40de17084051fe90b8633f867905c13b0e2f2865c9a87350c6bc47358cfe19e439a867104961a0c124879d0dba3b0c3c9903720a60a1c8774ec3940e1c8c8744eb393be27843918eb29d7f363c8984eb38f3a43ca752d12b1f2d27ce12582491d663ad47528ebf1d860b1c14389de932f265c06389f29d9b3b344ea50bd8bbe5722837cebd1d7211c475f506188023bea82cc1f303fe16c2827d37f28b5093e125824d049e35847cc8d6326a941262068f98a08f0e8c832504581a24de2802c1490cb940068af95889f233e444f94fdd8bbe19727e8c2fd2cfd3eb631380229f4318943e54a3f87ba1a4a4fcca3f14021c044fc4f9b8cf219c436e4a3f8e161c0c51f4f918e0628727bec46d20553dd63e796e49ee3173cba64de98c3237a2791c24b002e008412781c32716071a77fc61b2b9134e6b738d391f260a147bf4ed58cf219c412582491f123e6414382851fd64004727431d9f123eb418e811a931b1c0c4c64d07903e440c6834ecd92aa03e45084d538322354a6c3c00f003a039476680e892b7256c33886830f01256e00e800f024a256c7628d8701c9259e10789669d6f092c1248eb31d6a0a0c75b495b92b6) (q (ReplayFast.packedGroup 6 0x3eec01593171f0e3f5403e919722f6014c0368fc71c9a117421e888b22ca00b64e8802c80fb3fdc17993ac806f3f5409580011f7611bc057402b8d7a00047dd8fab0056393401b92891e0a01f47ea8d1f08de020401980af95360bd47b182dd18a63fbc39d8ff2810300047dd846f00aa00bc8bd95731f8e3d740ea92a680fb4b6401bc02b1c9a3eac01b8fc70926123c7f0897d00663e1c94480011f763fdc7268fd51a3e3524030c7f122ca27447f78d931ff500de9448fab00563934019845500c200da019c28f006501860158e4d00b611547d584a51fc210f444987f5010210da01bce4d00b600047dd802f1a3e4a8c048402b849601b401f9197057e00ac94d81530eba115424b8025024a041c7e380af1e0a0184949843c805701b48cb86bd2bca0fec80c8f871eba40841bf802b08aa12a424b8fd51f8e019401b404fa5123c1201bc0011f7610f444591651cba00b66cd8fee805700fc125806d0d7a579418780250796465c1fd8d8b1b1a492433294088003000472680371fd200ac93c8f96805700ac01b8fe924ca3f840008e4d094600b47e3826700ce1ad494d8f5d0b0e0d84b92807d0b125c240fc84431f56224c1a78274806f00b47e380011c9a00ac01b845506da3e1c027888d1006052c782806104b201ac0f6875d11f2049476380b101fe08b49b591790b0a0d2c11a8f97050e4c4211ac02d1f8e1aa401b845502963c140008e4d005609643ae8125093a3f54035836d1f0e07b447c8ec701624a5415f80610d16406c6ac823484b300047268037093a00b40a582591f063e5a12cc02d0002393401b84a11fc2161c7ae804f112621141b68f8708aa3f1c01582871f024c447d5834b1fee07e419b83a4846b3fcc81185ec82970db47c3802d1f8e00047268037093a3f54345802b009a01a4139813f1f2e028c3ae901b03f23d747f99023142d013e0008e4d006e12747ea84a11fc211540168fc70d5200ac452914d1eba3c1409f875c805b000427a8e4c800300ac0008fe9005a00ce4be8f86805b00ac0008fe90d2e0134016931f1f8d00b6016802b00023fa49328fe100fe119c0198285051e3e5c7d592890d7a464c78292dd1eba347c0eb83b7029500ce01580011fd249947f0846700b610e401680331eba161c0eb96fe806700cc7cb802b00023fa49328fe108ce00b403f919300ee3eac0f08ff72646126c9448f051a3e052a019c02b00023fa434b804d00663f5424d9296806700b401580011fd249947f094e90d6a3d742af8f0500e20ff2000c02b04b212147cb804f1f8e00dc22a807f0056109c0198fd509323e1c11a833300e601dc7d58f051a3e3d748a691cd000112662428f97009e3f1c3548293005a157c7828073046900ce01b84550056126427684eb1fc23b1c7f786811f0e0a4c01981cd03ae16d47ae468189d213b401b8499084e12147cb807f0056013411a8333002a01dc10391170301121696684848b6b054c02684ed09d2445c0774485806e11540158fab137a10de3408f8686db1a04015404f80f6013a11ac02b009a362c11a829505263eac80e8f86846b08d49488ff2846b013c7e386a900fe00dc22a86cb005601346c582351fc212d43d58fab203a3e1c21b8ec706da3d740eb88a5239a28121b6c24b005601340a9944706da09e415f8115294e3c1221bc02b09da096636f8ff6846b016c01b84991faa17b496d86870469013e01b8455090a3f549488ff30d4e1cf43528f87052600b4b9388e10fe65cb478282db22f500de01593231fed00ae0158fe9006e3eac21b804f05220962027cff7086e013c7e380371f5616d40158fe91e3e4904726933908d25c4441b8f86886f013c7e380371f5616d40158fe91e3e11542508e4d052a016c347404f8b6a121c0278259a6723e1a027c5b5009e4af4726404f809e00dc7d5802b1fd209647cb87531379096601b8fab1e3e076c0158fe9234620d440685b5090e4cfc9228f5d0b0a015c0a7819d06964a72027c0371f5616d40158fe91e3e1aa435586a71f8e3e5c7f984870d4a4cfc922901b05ba3e1c7ae85851c9a45b48d18057039e053c1a58d3a806f00ac7f480370d521ab47e34037806e1a947c340378b6a013c7cb84371c9a00ac7f4868b05260964763869d25223fcc3598037090e12647e38fd500b617b2359c02b1fd216d421b8e4d08f63f5427694d51fed00de0278f970b6a10dc726869d25223fcc0158fe90526096476388251fde1ba439c868b1e3e00dc12089e32e4e237c8c388d704b61dc47fb83150f0d1a760158fe905263c7c01b85b500e601ec7828fc70abe3f5424c91131fed10de02184a103fe1fda12cc04f1f2e16d478f8ff72482393421b82591a7e4b147ae8f052bde26a221bc02b1fd23c7c21b847b101e3f548c3869c886f11542348fc722c64a74922928b1eb9013e7fb843700923b1c0278f8700563fa414386b31112393402c85b51e3e362c6c68259005234fc7ea89631eb909660158fe90d161fc43f9918711c2096436c8fef0e6e491a21bc04f1f0e00ac7f482870d66222472680591e3e00dc2da8d89086e3b1c7fb86a1252e121c24c8fc71faa4b6c2af912b005110de0278f87111239347fb802b1fd20a1c78f80370b6a1a8421b929709da121c7ea8fc704e6157c7824889a57a16d2359c04f1f0e16d40158fe90ea6) (ReplayFast.packedGroup 6 0x1c2c7f740378e6e00ac7f482870d5600047dd86890e9e1d947f98fd52a0e26747638eaf1e0900b603380011f7600ac7f4802d1faa052496182870d56224c448884511c24d8c98d82bf0e6e0be2016c0011f7600ec0158fe9050e1a244bb8a9b028604fc7638f050202495c8a6402b80023eec0158f97005a393402780531f0e00dc78f804b03f2018495980ab2e1201bc0a18fd51f8e3b1c86f92570cc101860158f9700a63e1c0168e4d006e3c7c02581f9009e00047dd84a9092e3f547e390df111645949748661098e3b1c0a18f16809700dc78f80531f0e013c0168e4d00563e5c0008fbb1f560a0c0308fe10096125c7e38e0106763d72025c0531f0e00ac7cb8fab050600dc78f804f005a393494d804a80c3014c7c3802b1f2e3eac141802d1c9a00dc78f803f009e12ac91c804ba4d23d7201bc02b1f2e014c7c3804f005a39340008fbb006e3eac1418d4b0af220d47f091bb0956012c054403780023eec01b802b009e00b472680011f7612ac97e951113064b7c3718fd50eaa0bd43af8a390b1213ec6544053805a4064726404f88aa00b472680011f76012c7e3845706d63f52025c6bb00c100b60008fbb009e00b47fb86951d5500b60318ff700563e5c0168fab00964c5c7c38ff300a63fbc37480011f761a343578243082249dc33a87710dba23543b5887f13a23f52025c04b0103000403e8fba80a7012c0168fab00563e5c0008fbb00a60a140404053809600b47d580011f76014c040cf87262e01f2029c02b1f2e3fcc357804b005a3eac02c80011f7600bc6c58d8d0af21d7c78f80531faa020476391db1e0a142c94081411f8e53a47ae81ef00e20be415f82df080e09c41e8884306d22244b6240818ebe01140a384ef05f204f41fb955701d1014e025802b1f2e01640008fbb0af23c7c3af86af005e26e492a8ec71e0a04ec040951505f1012e0158f9700b200047dd802f1fc2012c7c382852a223f544dc8ec700a63fcc92a8f050276018c8d58fc71b2e220415f8fef0ebe0be2031c6951fed014e7f0802b1f2e012c7c395111faa00047dd814d0eaa3fbc37189d10926067c43f404b9fc21a648d58fc70d3200ac7cb805900023eecaa895111d8e3f540968eab1fe6200439b873b0dba3fbc33a91a71fed00b60158f9700b200047dd802f0512012c01688430fe62244a0580931fc207547ae922f0151012e0298f8700023eec22a845d08de3f1c7ea86bb13dd00b60158f97051201640008fbb005e00b443f88870fea502c0498fe103aa3d74917819e805b00b47e380531f0e00ac7cb828900b200047dd802f00fe012c782808f0a123f5468f8091012a3d744688063084a3c7c2668d451fdd02560008fbb005a3f1c0298f87245e3f847fb934d00fb15e478f404b805a3f1c0298f8700563e5c14480011f7614547f986af204a3d74aa8922f1d8e3f842c585791fde351478f402d80a63e1c124802b1f2e0a2402c80011f7600bc45f936324ce3d7415f834b00fa224c3fa940b005a024c0488fe11e3e0734092804b02a6025451196a8812b014c7c3802b1f2e0a2402c807f1a3e023c25286b680fb00ac2cd405380563e5c144805900023eec017869100a619dc78f807d0fe21fbc8b29187237636e412d8317063602047ea80950a1602a686f8fc6812b3fdc34a80011f764ba426391bb107a00ac7cb8691048610446c48f05011e02547f782ad0dfe14247e386b526c6478c46a82c50ada21e43b9408f9f2e3fcc2c4928e810300047dd92e9098e00ac7cb8059005e26e44e88ec71fde011495296f51fe64954782407d80563e5c02c80011f76014c33b8f1f05120e1c017807f28165bc404980911fc23d740e68153245e3f1c03e8fd51a3e479c0078f231b3e161444591e280fb00ac7cb80011f761a443b584a5201a096c18a8ff729564c3a029c0011f76013e22a845d08de3f1c7ea86bb0ed64c3c7fb402d88ba5c42015c05300563c7c0008fbb009e39347ea846f010200b47d58d511f0e01f401c92892aa23c1476380550162133c04787f122ca1fe421280d30cc61f5a040d2891a3d00b60278e4d23263d7402b80011f7611bc03e802b1e3e00e404787f122ca3fdc0408ec7066a00b47c3408180023eec33094b91f0d01f60278e4d00563c7c0ed81cf1f56464c7ae404f80023eec0158f1f007240640368f87232e0afc0278ec725123c14058836b1faa133c094901b1fe601f406a82b11fde3d8c22a849712563f1a03ec4cf0d221ff43fd88e711061c343308fef08aa3d8a027c03d009e00047dd806d00563c7c2bc8fe109565c84054802b0d7a08142558061a46a3fda027c0011f7601b40158f1f11f207d401bc5791fc100ce80d8ff280571af41258d8b1b1a00ac2c280331c9a454c03695e5007e4ca47f0919707f6161c0a981ed0eba4dac1b9802513d2442c153860707a202fc10f80ee806710dc0198f5d00a63f5490480011f7611bcb7880611fed00ce0298fd50d7a092c0a9919300ee55cc7d5897d057e00cc7c380371f8e48bc7f081e1009e00047dd846f005e01540958d5d01263b1c3f780450b1a4ac4012403792fa3e1c8c98fab0d7a55cc019815300023eec0298fd508de00bc03f824b0872016c6ae91e71d8e3c1468f8045006e024425787f103e2367a015c02b00a7014c3b38ffa80a74eb47fb402b8002))) (q (ReplayFast.packedGroup 6 0x3df401c803b115100ce0158fe90d561a9c0198f96805b00b403e8ff2805b00047dd8db71f0e00ec005801300563fa434486a7005a40ac36c84c711be23748dd88e9006a3f5446d8ec7007a050c757959701d23c1400e9283133a3f1c7cb84950d92579476d8fe104fa0fec2bc82bf1fee3c7c394869b03f227f437386850ef20dfa01ac0130056012c7f4402d80563fa402f80128017004c0158fe9006a3fbc0168ff300163934029805f8e7a3f54025c4a72451002e0258f9700563fa46c58d8d052a0a4c7d5800b1f0d014e01a8fef00963e5c009802b1fd200047dd806d00a63e1c1488fab2452125425381ff1f8e3f5447c8ec70cc25c7443f8f0523760b6c9618d5900ca3d72029c03500a5012e015804b1fd100b60158fe9005a3e5c025c28d050e39346db8f86805b00ac7f48d8b1b1a00b4005901b1f0e0a4c726403580563fa401a8f97051a0a1c1458e4d00be3e1a01ac01300023eec0158fe9006a3e1c1498e4d2452406c24a84a71fe63f1c29c8fd4806b00ac1968fe8805b00ac7f48fab20464a82005c69f289a097c005800906620c9c96491750ce60aac1b38278802700047dd8013005a39347fb804b22ca019c7f7858b1d8e020401a8c52810300ac7f4829505263eac19a8f86806b020401a40679fee00d40158fe900023eec0168e4d005e012c8b28d1b098e3fec3b08dfe80c700ac7f486a71c0d00d67fd802d1c9a00047dd802b1fd200bc02591651a363f542678ec70faa3fbc0318013098e1a240338ff30d4e1b6447087f32e5a3c1401a96f71f0d00d60008fbb006a3fda031c02b00c63fa2033c0011f7600b4726802f009645940158fe91faa1f540338fee802700ac7f480011f7600b4726802f009645940098fd50e7a1f547f98fef00fb3fec033c9091fed004e0158fe90e6e004c7e380011f7600b4726802f0096459468d84c70a12015e7f98739009d004e0158fe900023eec0168e4d005e012c8b28d1b098e1a2435480131f2e0a341b28fe100ae4c6c39b807d00ce3f5203ec02f26b1019e7fd8653246615a202bc6a900b6237447091bb0fe611049a185852559004e0158fe90d5200047dd802d1c9a00bc02591651a36131c0098fab13f60a547f097151fee3fec98d87371bfe3fbcb808fd50ca6162c02b8568802700b4726805b00563fa40008fbb005e012c8b28d1b0d12004c7f9807d1faa17b426787d500cd01f60098ff300563fa40008fbb005a3934017804b22ca346c263807d0eca1c6203ec02b1fd200047dd804b22ca3fbc39c858b1d8e01f4040c76d1ff501f60158fe9005a393462982931f0e0cd47fb4013805a393402d802b1fd200047dd802f0096459468d84c713864a44782801300124b0c44987f500fa3f543ac80811fde162c763814701d1020637692171fed01f60008fbb005e00ac7f484cf0faa5cb4033cec71fde018e14983791f0d015e0a38ec6809700b4726802b1fd200047dd888b11d6012c14a828d05261b4c3678fab1f2e3e1c0318d8b1b1a45ec92f82bf05ba0cc47f9943f0e521ba47f7404b80563fa491487f100023eec0168e4d005e3fec02581cd0126016402b805b1f2e3d744af8fc680c710fc7e3406180563fa415f82dd0a023e5a025c8df0fe200047dd802b1fd21a2402586d90d521a9c7e380631fe5012e3f8802b1fd21b340308fc700c63fcc39e804a80c700047dd802d1c9a00bc0158fe90a2a3c14b9692a880c3222c0008fbb005a10fc726404b935e3f5201ad16525d2131c81c402d80563fa491480011f7600ac7f4802d1f2e406c7f980632a023b1c01a87a31fde01847e380671f0e01b495a8f1f1fee01f47d5804b0ec63fea03ec02d1f2e406c03081ff25be5c2428d406380c23f1c0168f9700563fa40008fbb00fa3e1c1488fab203654047f98ec701023f840ff92df2e12018a040c02d1f2e00ac7f4807d1f0e0a447d5972f010101f60308fc7005a3e5c033d6af008200ac7f480011f76406ca8088fb02923fcc76380639e0a3f5439e971c80c300b47cb92452b8201b412580011f7654048bd8119006e3f8403e803f253600940ab85b0806f54048bd811905b20afc94e834b0d924b9c78292450b0a01b4125802b1fd2271c2cf8f1f1eba053c02e80371f5652ec0e8830f033a00944078041230e468c7c34037aa023b1c05880011f7600d42088d8b245649647c3812504821f6a016c02b1fd200b47c380370516017e0568faa806f00b47c3803700a736dc7f74037805a3e1c0158fe90d5600047dd8689006e1b6446f91650b163b1c0298fc702865af2029c0011f7600ac7f486ab0d1214fc01bc02d1f0e01040158fe900023eec39f8fd52e0a0524b848fc7014e00dc8b2858b1d8e565c8018ecf04b900de033888b258500b60158fe90d5600047dd8287005a3f1c01b88df2636014c7f7873f0e724aba029c02b1fd248a40158fe90d560a1c0168fc700de00dc46f8ff700023eec98d8737107e099c95a8f1f00963eac96f8f0500be023c4848ffa809700ac7f480011f76468c41d88851b7d00de0008fbb007600ac7f491651a36131c01b804b009f1c647f7404b806e00ac7f4828700023eec344803b230e096c04191651a361aac121807f08221f5438484d30e0a3f542b783010ee60524405813715bd00de0158fe9050e00047dd803b230e020c8b28d1b006e) (q (ReplayFast.packedGroup 6 0x94ca1b40958ac21972049c3f1222102462a193ce8107186c9e7407d87ca46d2030c2a1059d012e51c8eb8801f003c50640218b9a20a2007c07d00960184007867f0ce20bc42058405285627b44ed89df0e2a00844c5870307ba0a846b794f10182485203ec04b00c2003c92882f113da279c4ed89b113be0f74033d521121643f4a2e404b80c2003c33f86710496019c03e81430106102c2028715004235bc4fc8d7f009644c2047c95914725d0a041c40d00cd01f6030824b04923e6c69c406780c2092c1248f9b1f123fac1438f9880c30bdc007405387ba467438593b480770c4c7329009051a40ca01bc625002d00d63819108805b440468540218c02180c898401da1fa4404316802d0461005e29b96d8801f19c41258683006e005c2068769081610143ab876d001e083c898835108aa41943c48dd11c1237e46d58dbd13ba384c4de868b1bce34746f784951c05003e007801d01ca005c202840b081a00d41278021042244c44b48d671a4a0a0c7744021806a00dc4ad800f003a039400b876d0eae1da420682f30cfe19e433886831b6a020c4f9904b0722265a00bc03705e600d433f86790ce2092c0078683003a01f46da808312b6005c07280210076265caa589908077348c02984011d6d00864ad824b136a26ec4c280671381005e01a803712b601f434186710cfe0bcc33c8db50106092c1f1803b2876005c07c963f1381005e34186710cfe19e46da824b001e005c1248a07141e008413180611b32029a01dc24b04923be477b803b05064182041c2f313be26c410689db05420f7407c895b1a5e34c44f0822f103a523c4c583e322621004aa183031df501f601a86790d06256c03e89e10f3a02063c9800080fb00d401b895b07f20844179824b001e007403e80e500a6265c4c882691ac644c4203904280fb0fe4108824b001e0f8cab391310c1225a46b19199050a3ddc67f4067818e09a475a4065a78a4542031c86f27d901861258f9904d23b546ab8a0880bf44046ef405b8f22000202cc0c10651015e9d095a0806f00dc02b83dd1401015e01b80350ce2003c341801d00ae0f841f187831356039450080c71d89015e01b8057041e19fc338800f0492007438a80e51402267c6914057806e092c02b913112d2358c4c78d67050627b202bc037006a19fc33c867104961a0c20083f507f20fdc81b8a1d1b6a27547668a11041a550c77c8efb05820c0a02ac18b27c5014e6928d9d1d6d00de01b83e307c2102c20386710cfe1c541248ff10e06263418e89f08097369c6dd82831b9900de338867f0e2a00dc01a895b00a644c46c78d7f081a1c0c7c8804b1ac9014e338867f0e2a36446c0840d0e063e446b3804b8722276a01dcd2f1a6244c201cc5e52b9100de341867907ee0fd417084050e6a3aca01ac035006e1004203840d126a3afc33c8671049637046d782870dba383a01bc035006e102c2028039127e24d44aa867f0ce21c5449b870304a635fc6d391308073101420589550cfe19c4125800f049a005c00e8715126e1c0c6bf83551b4e37346dd8283126900de01a8955049600dc1f0840f05c20fd41fb894112761c8c8288269126900de49a893f006a255433c86710dba1b4c1cb906c806b24d449b8035006e24fc129893f0ce21a0c1248783072e404a01bc035126a092c007801704920f8401b8769208e028c12b403787c200d449a82f31276103c1fa894104d2093a01ac00f003a00d40728937126a0bcc49d824b0802101c206803704a624fc1ce894104d200e46e0913080730dc41588d26806f09246d78dad226100d649b8935041e0f8c01a893f04a600dc200840d1b5e44c201bc937126a0bcc49d8035127e094c1f1824b006e25044b383f513ca103c3b48da4806f092c124826907123ff201ac3e3126e0f7401a892720ca0e1c1ce962b128100d61f281791b0e5142019d10121fa5644016d3ff29cd00a62ef92228017017405887da800300047dd802b1fd2002c22a845b08da11d42388fc71faa39347f08029006e5c14752402980563fa40008fbb001611d4726846d1faa116c7e380292e0a3e1a014d2cd1f56002c22a80011f7600ac7f4846d1faa116c7e3806308e23f8423a8e4d005207d40fd8f5d1e3e468c41a883d204a00dc7cb4029a59a3eac005845500023eec0158fe908da3f5422d8fc700c611d4726806f08e23f8401b81491f2e4a7c0528f1f001a468c41a883d204a3d742cf850b24c5002e0008fbb00563fa40168e4d005e00cc7ea800b0fe2459468d9701098e3fbc7fd80138ec61c62005d2cd1f5600ac000802d002600cc2588fd51f763934017800b1fd25cb48c18f051eba00a402c8f970d920b6cab940298056004c000802d006612c425b8e4d259a3eac7dd8fe923063d742cf802f00163f54b968f05012600a40e681db1d8e3c8c8e94033805a3934005801300023eec0158fe90a9200cc3f791bb2e263f1c24684451fc217342de8c5a806700b4726800b002600ac7f480011f7600cc246850b088a11247f08f0500aa15e49a18f1f039a075c9818f5c8067004c2a6854b005a39340158fe91f8e016c9618893108a00cc03082f8806700ac7f48fc70d52002c0008fbb005a393402d92c31122238498d80130a96150402b402d801600047dd802b1fd21a240168fef006a3f5439f84cd0066) (ReplayFast.packedGroup 6 0x104ca15894308fe1b4419a895686cb0b7c458889705ea0b842dc862f058a104420989a1133624b423f8c430da21f3c4d642df85be0b82193c411082e15f217ac2e10bc216e419383b705ea0f241b2897487930b842dc83c911620b721e4c2f5076e0b842f085b90822105444b88a1086e135c06080c926ea257217ac3b7064e0b842f085b9058a104420a8a2112de0bd416e899b1162129c9ba43b7864e049416283b7079228841b68a32879314a429a8a40876f0b1417085e10b720edc4b782f5278e266a1dbc2e1064e17842dc852912ea0bd49e389a0875b3434685437381561b8c72243358f9e0cc62ad865a864f0b842dc8335064e0b842f085b9058a25744cd833106cb10dc44a8361915a0b72198c2c5064e266c17086190b72148c29a89ad24e60c4c4c343278c324c1c0af81e105c217842dc8411082e15f445888af112e2444198836106260c9a1b0c2c506ba27d2198c62f058a148c32d87cf06ba280c29a89f485c30b8430d834905c2186c98381e10c5e573c32b833106ca0d841db436585c2186c98381e10c5e573c32b833108820b141b289c509560dcc24643658c5e0b84ae7861b0cae110498381e10662148c9ba80c1082e1054106862d0e0221d21b0c2e107c60b1422084c7082250e421f87851f710cc63e7815f13ae13a4106832c864f25842ee843685c30cc4170843d08220b1422084c709d61f3c36885d107910b8620882c50882131c19884eb0f9e0c9c27782e108820c9c2638411058a0cc427587cf09de105c20a892d0e020d841b984d5075a257444d94ff10e618b41b244ef92ae26b42088415270913ae7f18fbd010a10c47f5804308fa393a198c32708820b144cd82e109d50c9e22082c5066210f429392511336082c4e283df0c5a0c9a198c441058a0db4198852909d732bc519433188820b141b685230662255a274c62d0a9e275a220c4410c5e0b142088fbd0cb21974274842f0d423fe2220c7cf09d611021b9c411082607342ee837289d75d3c3e782c514421b441e482c50ba228821e4c41108260f22255c3d906c1129e45080c109ad10f616293db0f9e26b421e8334894b174419a4499841608344968495a4a2261a246c961287226fa242c61928d51206024923e88870d4430b4441ae9e290221fc7d9269657da1b9c0891c863ecc1b98fc0887b174451944378822104c0448480884f18b443944258f3e00021fec431085e002473343b78e6e0b14208841312860edc36885dd07933ecc7ec92751f810ede1a4892886e7010c03780a486db149c297894286cf1b4423f42e1882210541704365882210544e289c9130e149c1704353882e104c3c893ef0c520d4a1b0c411082a14bc38093f92a410d562fe88c285b321c4b2a42c585b20b141b08355066a16f42ea894b29fe24a21b0d25105b30d5416c82c51262104420b92fb066a24442dc85d5115e25842c080a102be05b410483a3137d0d5616c82c5082210541aa8931130e186c8ab942b136e03044e4919d0e16244c45084da86ab0b140f083f924ba24b217ac411082e0bd218dc81f2c910b162a482c504160f7c18d86330676197418e91eb0f9e17f42ff83270c520d841aa8a37295a4894b0a823d249d0d86524833529fe17544c0433b8b720cd217ac2f529bd0cd6208841723924bea18dc2d90822105c97d8911115e15ec2dc974f0cba27243e7835513ad0b1616283b30bea0eb43df890b21fa22d41b081e12baa062c19a9395134a06f44cc42c585b20b144c3861b00520cec4e742c588260784aea8365058a18a44d2831b0bbe00a40de90ab23e217f48fd922486cb16f42ea89a529fe25721b0c2d9130e186c01493ef139d0d5620884150a5e0b8219dc62906750d3e319861b0cb50cee2de82c4866f242c97d4335882e104c3c8859281ef03dc0788233275e20c43c689231c721524199c44523d25852194c61b0cad0b6616c83290ac20cc63e7865c86530b64ba78328865b104420b841526c10ca631883290ac618b416c820d082e105432b861b10e2247419383df135a0bc4999899286530b64ae4861b0c5a08342088417082a21cc40e889b12160ca4196892d135a14bc9fb432d87be5924a908956865326841ef8327882e10544398726863b18648bb431b888a269218cc70129e10c4e10683038c5a0b1217ad39b10410b863808a4681ef111407b42df8b720b7620884170af50b6631685b9041a0b162088417082a4e6c2fc42c1810e0e540f542ad87c24782143c3e928790a162a18f0884fb173c8a8941b122a17c4451802284eb1d1447a945a811f01d491e404b811e012a139c04309464c920c0c0452d020602138d3a7281d097e18a825b8f0a3ea212cc6d307361ed2127c639097a1874072824f07920f048cc8011044d093e10789450c2d09361f18dd68497384466342498c62150c96542438a6e5282120c24102ce05b457c4241975a05945a1423582725892007c00f1a9d08be0078d54843f003c69541e1801e378a0ddc00f124905fe007817e81b3003c06c4011801e00420cfc00f0631053600796448297003c58b4141801e2b6a09ec00f148504a60078a3c822b003c39840f5801e03d2083c00f0e5504060078a3481ff003c51440e5801e288a06ac00f0229034e00794e08163003c0dd40af801e282a056c00f0d09009600780248153)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c26a852d07c60fe42e685e91aee109c173429b8536190226ac5cd095717a4253cfe30eda3f2a251cd35091b18941b08b98882b105429b8c9085cf0b9c6444441ac6203d220acc670b523242187c627066d0a6ea7188c884ef0cb413b830f0535104605d8ccf19f6323ca0b8c5a861f0bcc4ca429b865a123465b4277882a189c196841105e609dc5b38017165d09de1968411082a0bcc25183e30c4e0fcc13b8537002e46c4b5d86431f1a0a6c61580f10f1a231c38f840d010e440472795dd2c5a01ac63e806d226909de1f1820f0c4e0fdc6488c5d094e148c2968cf722b2110488090fd2b22577443d945b29ce062c67280f10e3e1e3476f851b04ee497c89a4277a1fa539c3c691012b22062c1c08277256e0c3c07144a78c86232446691031012467487d8e2519ed128e313832d09462e6464895fd0a6e322414d8c2b081a021c7eb96911c9d128e00b84a317a112962e694a2887b45445d84415865a104431282f3087910462088427165d104619684110829128e2e794a28933454461e44958c4e4ec400b8c66891b02ec6678dfb183d11fe59e90ff16cd104623f848d22021042246d5432bba328a23fcfad118e232488090fd2206550cac894e722a2062c3c6841d193111063128ed885370fcc3128c91185614dc04396bb0c863e343c688c7119a440442595912bba062c63e9021070231cc13383d9072a0a6c39c96d6887b2fbc00b8c20886f0fcc106954301f20a849d7878d1e19109e3128360882f5d4c7d644158c4a0d845f744138f26302a208c8c71f590f262ea938125f50edea33827900ee4c121c2c41d23ee18f21b2c7bf2276503a196c32d151a0d940f08a7920e203c411e8abd155e4dec1508ae10766341c5748859059d0d961b2862515cd0d961968a8d06ca2b9c1c281e114f10e16557937b070a2b821d9c6190ab649ca1c2c36515ce18641968a8d0a8608f46839273157a24749998ae886cb2abc1b0c3dd066f1efc8af973a843b207c19b405d80ba03ec10e433791925cea10ec81f2206067c1ef94d9043a54840a780310fa50cb65578365157a0cb45748335a8ba49b448e432d955e0f741b28abd05420cb4564833515a60d649f64335865a0d8419a8a62865b2abc19b8a79278e0cb4573435987e6083488090fd06b221ba19bc3dd06ca2af4150862d07e608349bd8ae10a8a0cdc88090fd10de56443e4835910f61f2c17d818b0f1a2b4c078871f07ea146c8bd838486db4f4c1994169ab2205a443d436586ca2b241798ae9155e505c54f43678f3e02021b2c36506ce2b9ca1c8a630c5a0bcc5578ae907ba1c0c3e0890b2206440419991a115a50d9e1b282f315d218b455783dd22361a4c485910315c24404199861d15a64464aee8a6286cb29e41968ae7155e18b49bd8ae105e62ba489e8d0312150cb61f985cd295e0af491d832d15a50d8656483990f0a097c2068ff8866b2b241d0825f072e2a7a0b4c19f00ba578489b811b122a053c0b487e9033a545c99e880e866720ac48e94e72b220cb63c6818b08390c9e0dd96a685c32074463890b2a2e576c32142c58d4210ba11fc5b90625067e11f8625033e105c20a820b0b9a14ea11fc2c5033e104420b82e112f6059411f89510176284cb088821115e0c9a11fc19f058a0b844bd81650822105c11f88ab064f17542be423f858a08fc92889d285c3067c1ef82c50822105c08d836f0f7e057c5098911074602ec45789510af616e42e88ef114590b7e22284bd0a82584a0cfc2e1058a067c16f897a833f17540cf42df85c20b144d3819f0b72105c20a85bd148a53fc4e9820d0c5a0cb4438815f123a4c1c9fe94e70bfa17ec9f88a1a847f083416f400f87f218dc007934e816318dc058823e86275254a6140e381b6038c01242e18b9a067a127c7c90f961e3438f833283cf045c127419f833e189419a419f86c20b841628a45033e079c16294ff295a25ec1c98a1a833f0b140cf81e78626274a0cfc2c50c6e067c0af94ff07f225ec8cc818b064e57ac0f3419f8c6e1044209934f07f25ba40599199033e01247d9859f1f5d003e007919886c30b144d38625082e10541b082e1134a0b144d38987295a52bc4cc436387f204021b0c20d0a750d4e800915086071e44181433b8676121c24584891d210cee19d8e7f093e3a0219dc4a10946429a19ac64106c2232217ac26906c50b760b38582858b0b741628335144e1744252831305e90cd62de82e185c20ecc1a9430387321ec217ac9a503c2273a170c41708261054314879111710b7e20b8415084d0b7616e833b05c10b7631782dd06060b7c45588af21fa244417a83351342310c3e789ad0f761ceca2d8494866b0bd418182e10b720784a15831313910bd617a82e10b7224b40f0831312610c0e16e852305ea18bc1628303125a0db430d927112ad0c0e16e852305c216e431783030c364dd4983865b0182057c3e78411082e10542be88b1115e228448884db0e024674501430385ea0b842dc849924a20c0c4c342dd85ea0b842dc82c5066a0d9c4cd892d05ba22c444b836505ee26b21b3c2e10b72104420b84150c364dd498380c102be135c33e857c86cb10442098366866b0bd417085b90c5e0b14208841305be22c444b83650c360cd4510894708fe1b44520855124e10cd630d82f505c216e431782c50822) (ReplayFast.packedGroup 6 0x1c8c368853504e91046380852f279a4f943688caa859b078426d8bc8854713848864263872e02a2126d13d2426241a11dc0e322b1006629687010031017e02f82f3065a104411d832d047a09343138c2117de547c5bb424dae7e093211dc32d047a08ec29b8c2104ba324211dc02d04c63b3c312823a84c708f401683f704c6189c3e894690475098e610856f17bd018603082a2849b2f4400b8b988477190c4649103083e454463941299cae190a02fc02d059a0934094805f065a04a405d8ccf04760e8467195ed183d08ee19680bb199e0f640948c1f196e323c25183f5086d017e016823b07420e8c19688410002017c331423b805a0cb411d8bfb18ce0976313836084775d04312848d07c61874b4693071d9e1e1402f93710ed209748a385b903f6190490d88c92206126202fc23b22a209c4485805f181508ee6019657197904a60948d2d094504a6196812904760e84420826284770cb409483f90476593c1dd95f1082908ee10b83f904220cb43b1876d082a06a488a94a9280a400c11d44158f3e098e000955f0f2631f2094c12907420e8c1c3826317322e245d8843d17760f74129891105fa5162131c3a307c618748ac96ab10824c1c000817103de07f40fc80e3260a01cc03a840d20923d7c7f18e4f04c63f2423388c0825304a4696879f08560002094c61d1d9e4564ab3968d260e036c3b481710252038c982806900e6081cb3585b90fc630f2126c2cd049a0cb420a8cb719f6323ca8f82a12ad22f3a24ac6d3072e1ed220ac32d082a12545fd8bef0542547c88d8b771226456442980c1120d105665c8c2100430fbc07c8020849b0cb44ca832d0fa23644126849f2abe105224fc49f17a10b3619682f90c0e166c28c8cb719ea2f3c1668c1e8a330cb428c8cb117923064aba8dde8b37181c19683e30b3602ec667878518b65aac77e8c8e8b370cb42cd86270cca0d8464446658c4e14b476b88c71192440488191c3233a319a331c7932ddd181e016832d0c0e198c05d8cf5179e58646674663865a03ac2fc86631d7614b4696879f01023372331c76d1d9119863c98cdc8c0f00b419683e30c0e128ca5491150bf717ec48246078c0e109c64446098c4a0cda303c52d1dae231c46490fd22064674a078d2d18f9146628c88c71192440440f9649174a377c5bb45f98bf2032c0648b988bf332240638bc88bdb189c3f58dde8b6b592440f88c90a31166e5fd8c1928ea2fba2b7cc190da6158e38093e489eb1c043818c88893f2f3c2f38ba488ff127c3b7436786ce2d420cfc7b72329002e0cf800a800f067c00342a3833e2262133c19f11ad01860cf87de805b09dc1968061005a099c1798b6705462bf4a8f8b2e854707849ba9399161e030406d8b2f07e618b4381835d1216244c87e88530f960adc38f824929ae2c7c03a825302822d1a133c02d05e601845af832d16ce099cafe8afc84cf01845b3832d04ee2d7c29787010c360f8c9ba8631165e553448283dd016e4424a92871f0da214742a48b58805b018413b832d167a0a8c57e826708fe0ecc0168b0e88ff0cb459e8b5f28ea2cba166d6732c91099e030832d04ee2cf45b384f504ce11fc587426785462bf4319907101e2158c39183f1063a16e497d890b122243f442b88af266650cc3e382cd0be22d443c68267236e18f45a344f5967a0cb45af82a315fa1c0429784f5161e41c4078856e89eb032427a42a383c22c3c07c862d05464f1c5b342a38e46024c1508b2e80c30a8c0304593a50e070a2c6cbfb1842304c39196048b174744a0088328b131f3c76445878e0258ca025c04b12b10c6eaa190ff10560c6c67b40619a6a01822beccb92bfa32c229fd1d10a7e20ca030c27700c215f41d987cf259e0bcc5bb862d07e612f4318855b0c320cb45d295431062248c3e5871f2922092470590631066370c9a4458186a24aea2bec32d00c22f242bc82f3174915e6a3a8b9889b72e64a3a84da80c32f4413b857900c22ddc686890b22362e62030c27717a241c4078823d174a2e641ee87031e1601822bccbd117921c045e4832d17321c6407597328adf1c8c380852f231a1d0c1d583a7221d13be15090f286e7343440e402d805a550a151c27709de4f1c13b8373065a0a8c9cc815f2e9e34342dc881312163c3c1ae8c2a8ac717acba742a3a732057c9ba80c118422fbc2b1819f0e060f744e684c72e9e16e43df91ff1216244448983b1054643f445788530afe160c15b85f10ade1a4497487210f95158e38183dd0a6a1b443a38e5111e514e61ee87030f86509a1b9c27706e60cb42a4939902be186c8d285b90a7233dc62e8f0f102a440c8ce8c908a7316e40af853918aa0e6c3698f0f10361ed229cc52f0a710dce1b9832d19e2022462e856181561b8cbb24373865a0dcc05586e3189e021c3698e4486e70cb404486d106e514e638085388abf44a443d454198423064b378bfa8a7f418ca0045399f9e37fc7e945019f7a194c7d944f581f204cc4028807220222749d191c289df078413b44eb8f260e4ca148dcf2cce23fa274c7010f75136e11e8ba489af059c79f44d585fa4f82251c36719c509de13b8b65065a17a42ea80bb1ad10b9e6e9879a84ef09dc19682e704ee0fe431c974115fa0f8cb1785cd0bd21f8c7f18b472c5a04743e842e785ce1f442ed89fe85cf)) (q (ReplayFast.packedGroup 6 0x490c2a58fd70dea2414abc91f12dd21d2c354804b0942047200ec5b90c8a2324881867701d600742f6861f07e255c47c6878d0e3e1c8416387871d921504098478781965b2a163c2c70d663e3c3b68f988e430f8431a83f5083a0e740df859f081e1db4908401d8cee1914464881f118e43f488086252d9a0f14390805510f64684163801d0eff29cc9bd8aa8803b0fbc8bd904900391df68ce8bf28cef0bdc33b854d0c761f447eb4773888a0152342c5b92889187e8ce861e8cef17343b9863b0aa61a122ebc5d70ced0076463801d22f6015230fcb6d17ce187c58247738b9a1b7c3b94779a33a2cca3b9c63b1db91dc631d85cf2c8d1ab62ed86ac8c1b2efca5b8c8080ab43f4880863529265644a73860d00a91d9e09980f104a91d963b280c901962e3a3b2d4cf14dd16fe1f88b06867314ac2968a66864f0034193421fa49a087a195c33906550b762ea82dc855b0fd415645658b7e15923b0c61b0071122e245932c846b01a411a46058c1e18123acc1cd113d1d4e654853119691d365ab853116c51d163918732847f189c48e882b1192539ca2d959110f619043c6871f031603c411f473987e61ce239dc5db0e4d1ce62228635220243f4119823101e2062cad893010e3e1f342db47358b9a1c9e4148f5301e21c9a399c5db1ea51cc60a7800a8e571894094417d87ca05f411144f78c4a13da1e2ca571cda298205fd10b078a02fc6a044c38986006a10fd203043d1c9e38f95b08adf18342b747219ea6516c1f88a828e2b419c86b41df881a077a386c5ad036257e2384c3f512f11bfe0c18f1c8ddf1c8cbad46ed9d1e3da40e78f3a8db31b642d946e987f206d2373c3f5033d0aa69a382a88dcb19b437246df8c761f42098c64511a604c236cc5710f391b3ea738b06838311148ea40e7a45a039c0e041b58c6a46640da80e48d9b16cc2b8913e8d430f44350877d0b610706b4081c08d93554c364828b2be51b267bf82831f251af602191ec83bf3f347cf828b1f1d07260e48e291c76077c72146b78c221a8235ac21323011ace8b6946727ea09e4a3b95d88d5b172c59c46ab97ae16a45f146a9ad46418c0c246a18c1e5a0c1e8469f8c2658541a8463fa29646ca21ec1670b9e10f431f469d88fa11c473846838d063faa34dc52b0b511a56011916129bd1a4e38f968e8d230d3407f468f8bfa548a346c107089e1a02345cacf0a4a2b42260c44509811a2616f82e31b311a162f78fca8d07116c7e44681897a151428b44e18bc6138233fc8c92dc519f688090fd0cf321ecada945a8cef173c58546718c762b64b32434d84260d32332c043009a080a330c20729ca0812303cb131a6a2dea2fcc5cf1625166e8c4869704ad13862a5844509c116362fe901e8afb385c322432baad60caa2bcc74d22fe451483a427d82ce09f205fc5ff017d0c4e92183128adf4aec2db41a5835e06922a0c07f023914663c9912689f70e449f0427184e229ca27cc1b1083913d6292918e834b069401244e1a42206bc26044db8be2506a252c38b1fa1128e2a5824e893f18942524499802a00240c2448d807e5c3a00dc01b02aa4d1221ec817058110de2e685d516c910567819424863717443da430b802a114a151d5cd2a8500ae7b2802a84430bf41c6960e80f71e4c623405f9bbe440446386272a6100b611082f30636088403d805f082a0cb401682a3075a2fbc5ef941718050a8eaaf8c9080b319b497f402d87ee00b41f083a328d20164151924725f624543f494d902be0c2c32984fb0d4a1a84a41430b84125614184830b086d0a8e15191d0886f0814104806b03950a8e30c86fb04f653c448a87e9054653640af83450d4a1ccc37784f88547186432582a28857010c104441580f6085c19680eb0e32105467b937b1921105610b85f909ea3b0218dc23d0443017c11086192772088403d805f005a0c6c196861900720eb497d91050b1910463cf866300010c6e02f82210c3200b4108863307f25754b1781a106360d4425e86170aee5ad49268248854b1c8c15082a512150c6e2f2831c844301ec02f82210f9e085c19680eb0bf23b22166c7851de5088603d832d08220b34110852f19620c6c60c441180be00b41fc9071276e3d442088cb919ca1e4ca338c5d072209a4829840d2081104602f83f9005a01ec10b8f51276e0cb42fc871909ea3fbc33193bb0cc10b3665c831b184108861ef822121fe15f2110cbfb2822306203dc05f005a0cb411082cd00f6105430c8039178614d436893e50e062e6203dc20f28724dd49cc82f32d1a036c90c8171004a057c30c86310a8612f4ba7803901fe1e2c2dc81fd03f60d44371807b0c2e095c2b5941b18790b361968221059a2f24208841585e62f42208cb9917120f74b4d42cd80be0884016939902e205dc1f193750c36083c1fb863100720d4407482a7016e0f4430b877f0aed088602f802d065a0b342088221174a2ddc30c8de900721f3c5e1841517a109d63918274844300b49cc817126ea50e430c8631278e150c25e80391c160d449268220882307841d993b7174a2f445dd8723085650cc48f892110da21748938b88859b017c19682cd08222e942bc8bc88823017c01694390f0a0cb49cc817726ea030430d93c70a8200e4218841119ee33c429485d10846427484744118c5a10446588ce9082b) (q (ReplayFast.packedGroup 6 0x1c0452b852f1f9e15240a28b2b1c8e022c58a417f8e021caa067c7011afe3604067861b26ea4e641f181e101820bc42e183dd233a242c489910121fa214ca138b070d9e564443d95a127fa516c3c6818b01e22cf459b871f0aa20d24a4383f5083a522c261817e8b871c0458286b11649033e0678af1233a242c87e82f115e6517434940cf8e020c649bd959d019e242c48a91010fd253642e1868524a22c122e1c965024a0afc9c785c316091cae0758ec10e431c8406580c915e11c9ea9d936f16651c8652880d114ad1bd60df841c8d634f04a2e4685abfa1a12349d25115d91a16316870107be0c64ace96ad12162454067896b22021fa4ac8887b0e625362306c549049d170eac8873110f5012e42d886d00950ebe3c683ae85eb05940b38bae82270bd400e82e10c1a170c3388de5118e43f49cb81130006188411e8ca082270bd42e182e10c1a00743388de51192440c46390fd0226188488d823d18c9044e31d8565199a0e7408942f58c1a00742e1867105c2379446491030d0a446c6f282f511911a169e98bcc8ce3494401645c38b860074170860d18320fcc33846778e4650c2338ccf7005a1ccc17887231961187e312881d103e209c87e88c9122e516cb0e86428a574e5c0ca852a8c1b00742e185f985ee00b22e1c5c30f2225222d4c2530adf09a47b9454b873a09fa0f4c08703d1150615384a6895747e4b30818485c30b84255452b8f32504a255c01d005a170c31d85410a5614b42e1863b0955150600e802d0c4a170c32088c922061364a6d823d1192440c46390fd233a57ec552452b8fa227fa27bc2f3171d0b8617b9251003a13dc178862529d623343f3852b0b52150426c8be505c21aaa2a0c6250a5616a4b6c8c6689ef0074312863b0e3213dc2e184d90c82457c3be44f799221c2cbb444dd8f3e016a26cc3f3181d0d5e3c8957086270fbc60742ed8a62191200ec01d02660d5c5b1862505da298400b8b2c803b007411e82ed06ae04cc3128313183a2fb400b8a8a86270bb41ab85db09b2148c1898ad889b30d5c31d8645118e440402a854b0a825644222840d015613da19ccfad22be446a0b4d137121644040b4431387e61cd20cdc19b0c890bd69e98b968267007411e801d05ea04cc31282ed14a62c1429694a115da0f8c1798b1305ea04cc582870514a614b431294a115da032ca3d911b07ba137448795250b72242c88483b108e243f438f87c916161e34222922520aa17f448242f586ae04cc17683390c760d5c17686270c860c4c46342598e162fca099c35702663eb417a41338ade14b446687e71012232444e835705da18ec2fc81330bf2232c3f284d904b117e61ab88cd101213642b7852d17e6526c5f14259a96609645ea456f89b223343f3835705da2a44540852b0e0a4f9c53f44d986ae0bb42b7413381961c1426c81330e8612e4349456f918e18ec189c54b21fa539c3c6945b0e3e440443d80f12b22062c189454b8ee615a22a0c7730ce113de7cf81d51c81129e1fd91e08947490c02a443b94d2034454043c594e6032c5c9435785e60072189c31300a90bd631294eb0bf21902176c2f100390b8638293e6858f0f7c170429b87d2518211bc191072608da025c38f05e90076312801d0096319459d81df8bb60a6a025c01d0096109c59641319246093a025c01d0096109c3128aad0bb652bc3208c7b118e44048e194ad17d903b60de841c8097007402582f7167649445fc80ed0ea6189c65a96d918c903b61f9854d0e75012e1f8925105ee00740258c1d0e8a2c32025c2f7003a012c5b186210b52248c291874d1062228c098404b85ee00741f8874507e2176ca578fad24765b3c67088c90f1a062c881841d22a2333200ec01d0a4614ac29680ed03be0b1c56c8a6715ca2b0438c804b0c6a11149bd83dd0542242c48a8a7d2202228c1f1813115220fe412a8905233252b46be85cf23e2000c1768fdb07d23e542d0886f06ae0002163c1df01da007429682c71bda2962163c1df01da007429683f10c4a0f748ce870b1216483487e85b9094624320efc0ed003a14ac17b81df16824674928891517fe228c7d641df85ee03b400e852b0a4a148c1f892510c4a0f748ce870b1216440c90690fd047e16e41278c168263189c1f7823304621904078818b0d0903b600e852d0a4a148c0768aa51556295c1f88635088a176c39995710e4e52bc38f878d15022aa434f95b12c2a47c410881bd0add03b600e852b01da0bdc635412984fa301a076c2f7003a14ac292852307e249446438b330e762fca00ec72b025200745928c6b0e0203b4b1b41298cee007431285a90c86231c46490fd103e440c02585ed0efa18dc0948643119a20240658766825318ec3e885b522a2503c5ce8c770c1a0e74ab3404ba33a2aca00ec01d0c4a190c46388c9220604a487e940f18c645441fa8c61073a0c2495b94ad17c900762e684a70c6a1cdc33b85850c7616e400e83f900960f8c12a89050bde490c8cc94ad0bfe11542a585a11fae58547df80010ea21d2c17686b108763f347e781df11221a1c9ab404b809619144668809119255c43c682c728ea04c2163c1bd25d6107407895332206207cb249151172104c62da84f71725012e1e286252ae21e3427b877f037a1074a3d8a6d14962a9a00ec01d07c618d433b863b0bde) (ReplayFast.packedGroup 6 0x42688d85312789028605083a3079636642f1817b02121f2a182c30501da09dc262862705ee132cb9f8361171d132e31d81792dd203743e891a8898b03b418282770c4e0e8c12e8aa50b9a0cdcb9d83a707be233415e8b8f1012062c76781792dd2080463280c100fe14b409b43cb8bc63bc204ec3a307c208c4119818b01e208041838099013a0f2c9858b7e8773368c4639588867314dc6d9430587722cd40768bf5060a43e464c430587722cd40768bf502260ce47d688c722020fcc399830510f50ce61dc8c9d166a03b45fa833918c10ee607683b8897f5264262882887730ee413b825d16490ee613b8fad118e0ee4220c3f5061210461ce92b68773176cb01862706c2318a13bc42717c903b6076827729fe34b42084037975200dc5c74277a4a203b413b8b35022618940f38695173d09de13b801d02262cec52c8441167909de31d860904ee188c1dc85d903ce12fa1dcc63b0c1209dc1dc8de51192440c97d84ca877303d41dc84108c130f8400786450e961822322c8070997109c5c744bf94b22bcca518b2481db494426580ec893f03240638c7083430fc43a240ed81da068424f8a5b1a6a29c224fc4bf164e127c57a44bf8bb6189432088c9220619120d0c3e3097e0682322c35d25f62e420f3c63907c621f40f382548c2719ac15545c194da446c53e410b8a625b62076d25101d904161d19305020a042c09f87d281db03b4265c3f929fe132a076d2512e8203b22bec3932ca103b61f080ed0afa00740078af107ba0d94a568af68afb0fe4265c02d07e218949f7891f22b618e43fe9198897f003c00e44418a5a132a076c3f902260be425f844101d90ee61fc839d2d2e5292076c3b90b82176c1f8811301da047403f8f530e3e389c078857c87730ee401644bf82260f8431d84bf2ace003c2e685e9073a00b43cf90e2897f0be431d83b904ee17042ed83f1022603b425f45c194da0f741b295ae81db148c1f886250a6612f47a986412ae21c7c463878d2c2a43f40769395176d12fe31b81130c76191446390fd1f421c7c2a28681248643021dcc3f10d4e3792007c61d260e003c11443578c2612fa193c6252e71069e31281a727aa188434a8b32834f0fc431285cd0c82528c7a988c90e46207cb498a6683430444016413d8a665282088c5c106ad02fe088863924ba1f141dc81a1034e06ec19380bf0279203631287230e0a513a403c6250d2917662e785bb16790bb62ec82ec81271c7c04947fd831651e23e1d5890d4f596c463431f85fa0fa418f42cb87c65aaa132d21904c90a6617b87d110c1099e1368266852b3deca1f8d0e8347068cb30426d84da0b2c353829885231f0c15a428b8d3a1ff2006c00d0012072a144c80705120a2c14a8e62851341341448e96851f2034407828f05223a5a407ce6b052641a2406d011205e0a5472c469d901a1a74261480d88d611dc23c8e7490173f6c72381dd1e35201e8348e6b051a40f2401cf191e26075c71448019d125b1c2328e7c8ffb39cc7434433809a10ca3efc7df17e11fee03c81c28ff32fc43ef8c048fef054c8ee47efa2f6095a39cc62d0e711f760e687ee89f70bf427d478f8c6a06942db431b90ce0c6a183d585040105460a883f30c5a56843e4819d0f1e0c1c40744fb8fba21ac27d4679a20243f431a86788feb30fc17e8c488fe70e741848f6b0dba534c35c863c8fe317543da47ed87b651923e3c16d2c224554a2b43afa1fa215c43783af0f8d0ea61d487ec8fdf172421b47eb8c6a0d323efc25317c10996132943f09fd1316078919e8163131405845f78a4e17da0c4c7e1031255023edc791273e57ea3ebc79f2b8a00023eac25318911f4e0b982008f470e7c3d147cd84a6403a0d5c723035650ca3e5c011040d1ec69c888b322451e8e184958e8f13149cad6417382e605ec01247138ada16f43894247848a091c437477f8e3e1d362a4874c8efb0e34b4547798c521e44a0f915d0f7d16fe1f985be8ecf0fcc48c475387b2015a3a8c6290f2222dca0f474d888a47c4014474b87be0f74578474387e21c8239dc3f30e4324bc9f74693ac52467228cc5df095906ae490885d123e21b428c40cf8e42033c3e78693165a0bdc53093c715f603ac0d546938f9e0bdc9e386928e6b1e44597428781e20a1a1dec91900590a9e1de82a72a991cae1f2951902ea06ec11442d98ada0b62390c0cf05e61c82393d5432b9a13ba390cb3f16c2033c598919d1226214c27782f714c90cf68bd80f106791b3e45d941e8d77487c32c85050b2d1a4e07587211d911a163f387230e81170e2a485df2b71130e84090b908e63a22253c32f03c6371215bc4b70d7612ba0bfc6d10f5d033e0bf80cf0fa105fe0678b6116d21c04aa340cf8e32033c5b18b2d0e0635fc0bf82b714c2557457d861b26ea0f8c0f0954d1b022c3405a840d21fe3e9459d8b1d282e0e445a284a7169d0ade5b1870307ba0adc57d937503c20304586862d0ffe0bc459d42b796c60bc459d919b163905fea8e8b2c819f1c6439380cf16661de4385937b12162c0488090fd03c22c4cac893fd29ce062c5aa878d083a05163c28fec819f1c64067817f26ea0784acb8145233a244c3f38701056e294c29793e716050ade8ce891310a6242c87e83dd01821c04a73840d11f20adc7d28e470f4e0a3ca928a54828b)))) (q (q (ReplayFast.packedGroup 6 0x149487e8a7704e20fcc9f794e728b60e84196878d0e3e18d479281b107021a04288917a821319fc08483db09b6189c183810a89b72a14311816d09b504265348a7d0c4e042233fca7515122b141ed83068c8b0bcc262430782da0c1a286c50d16e1160e2c18c0082172b340858ac48c470424548450d8a1a2a121e2c3c51771120e04586d509050c1e31383070c81188617b858e8c134f74100458f826615ee31d87d12d090baea578baa832f316418d8cec82df15b431183f32b421e4448c891d123e248c0b788ad22b6228c2bd94790b1e50b40cb82ea8bff0f7402b45f9872e1b4c9ce86208b070dbc5b9433787b20cda260c62707aa0cda18dc3970dae0c6ca2b415182a2454225dc6eb0e5212ec477432187120c82253d151238e160a15ec5e303621302066c8c722025644464881f07b60af472f80cd029e440410683f3048e129a2a0cbad158a523c6374539a72e247c3f283fa8a5b53fc31c92510c4a0fe42e691990c82062c46388b528f200b2288c3a105b60e021fdc38d28410cbe299852515150c16197872c806b0f7401a4133862a0fec08e4019862a0064099830486af18541ab44bfae822db2253d591001621ea220c78720762fb21fdc21d074611020d6c309035a0fec0b944938926146a220c63b2af510467b586e087f708542a04361803a1f0c322421d843a0c54179811c834f0f7c0d3421d86c2044c10e84412b12232488188c72202129ca9384bf06120c5408e83fb082112fe5a7919d1651129e586919d16091106089801d0c8a2d7c3538b2f0c4e28fa1b3c2c306cd10de1ed8f4d1cbd03be077940686c318ec1b085e90b9a1b7c7f14361862a047431d86890bde17343e88fe286b3075458c43478c6a12f4348432faad60d02183d5e91191078e19784a703c629348e542e588c6429a170c041068d0b1e03b927a8587161426e42bd87b6086a15dc30907c245d4baf423f8db216ba10ec315047a04720ccc1990a2106ee1f0870882bb3d7c2068f4e82670fbc3e1411d8032044426240a187ba188c19b4019814200642fc40a1898a03b400c80a107de08341f0811d02660e8c34d8c9105424dec5e8817928a2030411f4133898e0b8434d8b66823b03b42628019014204741d183e102ba33dc644853902660304a288bc882bb05742988c9082bb05741f786270a622f4410e81bb2e750876010832c823b03b42628019023a02820aed42b005904ce1ed82a107de083489e890b1226245443788530fd20bec874960b04350476313811d0e922d9c3209603118e1104672411d8c7610dc37740a18a62308204ecdcf07222df202fc8530fd9006604e801905ee03b4262811d01420fbc313805f026629b41ef82c7220243f4119823129ce3e84161818b0f1a0d6410e413380be189c0ae83608143131c09984c501da047402f82bb0b9a02843de42bb898a03b408e84c702665144060817907de08341d183e1054208fe8ce83dd0e160aea10ec41d1551057610e94b6823b0bdc08e413186ca2fa208ec11d02624dec2da8a80823b131c09983a3223205e4a2880c12af25b8c46388c9119a43f4881880929b614b41f88fa10e3e04dc03f82090402167cb114019898a006408e809c82a3440c11f411d87de1a6c08e8151296e173415e9571295e062c3c6841d19010546313821c823b0fbc2e682bd2ae252bc0c5878d083a2efa00cc09d098a03b400c811d02a21a6c5f94151a96e207c33f413194d251d45b6411d96da2dec1f8880c8033027426381330746131407694510132030400c8a810a722a4200cd47500322fca050c3e107ea06c49b888ed083a579c08e409d813a0bdc04e84c505ca1ccc3138021066e0f74556409d82620b942628151013a0e8c04c86270a625cfc5e6409d87de05741d1809901420c1c2e6809c860f182425f415d8a8e028431d87d10dc63f5c7f5873d0e7e3fd48a78ff0813b057431388290c8203c446388c90996440440f80d9013a057ca6c41bb9192207c463910107b6397c10d80c1060d02660ae817928a2035c06e81bb034a0264100415185ca04c407684c50bfe07341f78627041a14c4378802115661734b9d82a107b652bc41482bd118e21bc07e90fd02a11bc62e6945f14f90d861b08a6c8bff18ec88c8ecf0bfe5144abc95b3249a480c3e887810de104c61728131098a173400e963b01e21f1486841a78c3e086a098c4c5034e04c22e0c4bd0a8a18d43408e0b089e0c9e057916e834f1ccc00e4131803a069c25e863507de189c09885cd1052190407888c71192366488183510b8218748ac834d01c61144a494131a8be16e41f78627238617b49d888310a4604c43b842e581da0c9c172460794d22db4289c6250a660f7437c918e864f0c9c31289cb066d0c9e2e68ecf064d0b9626280ed0c0e0b9417b8606864f18941b0832716d90b9607682e5084e2c12172c0ed098a00742a289730b9a0f8421385132ae25d6c5f4878d0e3e0fd4184863d2b321a7c17246078fa60074a1585310c0d1f4e2138bf30bce2a0215dc90b122621bc42982fb2b060aea3e5c11316bd1f1638f975a8e8b0a84a1e47338c6a189cb9d867d8cfa231a353c11316cd19160898b0e8c13172c5e345db8e46413a2ecd64b261d14c62e686ee899718d42a3946e898b0c14630830501da09745fa430782be02720bdc309060d) (ReplayFast.packedGroup 6 0x2c0328019002e2bd45c88113004605a401040238032005c0118bb100ca2bd40898a71003a002c299872f05be2eb2011c019002e00740328af50226002c26c8021ab4a2dc200ec625003a008400c85cf00ca008a010c019002e0154010850d17cd015602a801700ca060c00e86250c82231c00c84d900b6528c6398f710c76128a02dc01900160afc0668aa680ab019400e86250032008e5a584bf04862c9a00ec019002e00742e7806515e9007600c8017176a019400e80170032002c0118b71298e0baa011c017003229c429b86250c86233444b88c9103e231c3b980550a8210e40858b80803b006400b8af50c4a29c45da85370c86231c8808bb1083200845b8401789960084011801902de005c5f3862503bd005e00b80230226002c87c801c802f016c011816f003204443128c07002e2f9a02dc6250046136402d802c82230064011816f022618945428acd07e613642e78f53005a20a438f8511097a53f2079c4bd23e90076016820f0e5e0072076c0871ca5016e76c86350046044c25e861d0ee601541a88451069a08ea011c065043a00642138b26804308f4005401d8c6a566408f86810a8a187425e869f069a113c30b80e30ae20c9a005c00b01da00662e687e28017019400580190042131200cc01d0c4a002c00c811d099609f4197401d8016006408e806516120fc4312827109aa45443f18b0f121616e42eb90fd0ab2093a005c01900160bb403284cb15e61314138806509ea04c4b088b3d0d5a20742ac87388017006400e800b0c4e1a52005c2f700ca0474092836f169625b4005401d8032047400e805b09b2189c13884cb082e008c5d8405b8032007408e8417099606845da401d823a007403284cb15e90076138854700ca0d4c265815115f9006600c801d04ed008613e8b068033007400c8065023a0084312869506de2c22010caed04fa2dc200cc01d00ca0084088802d0b9a187400c83f1041e3d4c38f8545025100861f88360803b006402d801d00421314263873701e600b48a886791215008e01186350cf90086010805a825312f431a869f2d12170202dc019003a01941dc805b0e660cb202dc06502660d4c1894037a556016a00cc019006e019408e8129162500de01b85370032019431285e7098a2c1c21e86aa806f189400c8a9115064ccc49188a300ca008c52940198032138401b806505da2d02079c3f30c4e08342dd856d247620a47a9853b0f2e03cc25d403789c2098400e8339005a14dc31386431192207c29280370c4e0fcc1f1861d0a6e190c4638f8d0e3e46c407884bd0c6a1dcca3f8351069a120a292c065098a4eac1218b2486730ce413044e189c20982289c215024513862f6852328be16e46ef8831124643fc88088c707de189c03287712b12008c1278b6684c3098403283b994b20bb613e84c484c3007431383ef07722b3499989231062228c11980f104c20cb46cc8065158a0bb452d43b980ca14c42708a66803b00741dc802c86270c4c52d4511adb22a9a27ac5bb02610076032801c89c3105c54844dbabc229f226ac353161113062609136899750ac13844c1a726242a189c313150912fe10e8a5a8907038c114441f87c64dc2115d21926fa08aa20dd0032ba50b06410828105810d9e03581c286cb0e2426a4225a4324df4112433d87f24d7219bc2fd0542094c1c49658865f1a545b8431b87321f6a138c2f105ee019413883b905e2019418d8113003a2c3c2df87c284e300740898b3d16ce1a6c138431b80ca0074089903506cd00ce88090fd006621ec19e945a833b16140ce426184c2248a0d6c39f03590c3e1cc87f0860f0f843f942bd8c5214aa138c01d0f9509761f48744847f18a4a3c42278b721a720d3c5cd2b01003e1f1800e821b0434265419b898a326a0b7c1cd0439047618a811c8227073408941698c5a107a0b0c63509c1006e109801a821357b40b440db8dc61b4c12994712065019603281090c4e163c31085cd066e04cc06d8aa68017189c9ea957507be069c999861f10f656440b0816b0016545a098c3d7060d042e29b85cb09050426032852d0212042c0998be707b20bdc5409151122a228c48590fd07c604c43129371285a0bcc3ab876d0a662f945f595fb057a2fba084c52d00ca2fcc0848a810a6e1734296813317ce1894a1688cb0fca12545ea410980ca14b45f985cd0211042e2968065097d0426296813317ce0bc45ea85f917c9028631a823e80cb019405085e302661e1420d40a18c42028401640dba8be1912032c52d0266019412e85cd0fc63002032c5130c4214b409980651512130456240658c421734084852d0266163c085819b07aa189c10680db00ca14948a8805706ca0fcc485832d0d1643f40d883a107ea539c179878d1576562c1bf40db8c4e1cdc1f184c70c3a5a348ac80db044e057c0b880e300ca05bc1969151094e506c488846d0ad61f943d6878d08a21e3a0cdc62707ba0d74485891521fa228c8c784f50a462b1cb46915901b612f4ad0836529ce516c1968ac30f1a1c7c0d286352b321444705410b87c62a143128065065e1874113815f04e104262e6852d026604241ee830f0b05042608486210a66066c12e852d0c0d0426310852d026619fc084810b07b60c3c542816d04e30c6c53f410b8a5a04cc5348a710c4e4544032890b0a46)) (q (ReplayFast.packedGroup 6 0x33c08b81b90a6e199434f81e7872655820dcc2f707f2497408b81e1002214dc1ee800f0c4e52b433294ff019e126c0d9c38f202904869c087ba822f00449a7811703ce1ba208bc1b3002253fc00780cf0c6e0fe4b17934f295a07841f181b9081e095434587190bc6045c0a081210c4212940cd425585e61da43b184270c860edc27a870b051106e6206869483670fe4008934f036a079ca7f800f019e52b40f081b90a6612940d9858283cf00fc01e96e8837300440f081b303ce0a841f1800f024a4d3c1fc8117057e18dc8cc840d037246fc17c96ab0ed2095a0f3c1e10d2906e648784ba8367078405d4011a4a200b401081b32d3254fc0dc83e303ce18e48928011044506e60d99251005a00841fc83e3107221f498285fb233106ce1fc8ed324a200b401081b30372498c928802d004206cc0dc823b019e078412a96e9246e0f922f1cfa51c8e076c78d43e58bd207241ce83e484ab06e4928802d004206cc11d80cf03c2045c0a083e480230fe412a801123310f962f487dd1ad1091e184802102f20f94016827f2ade06c48d683810402178cb57423187ba2d4c3df403187be0c64517959d121600c4880824704621cc4119421d8a4e1c0410e469d8b9a16d418c85ca844b089419145598dc61a747f5409788de025a052c559014a301c35681e117691ab63558d3516951aae0528c070ab253fcaea81e119a2062c3a88bb48017002c3fa46a780161f7a067c00b019d092e005824a8d43002c6ee469f80163b9a34ec00b19e51a6e00596948d2b002cb43469180165a72345c00b28a91a26005964c8d03002c50c467f80162c4233ec00b166119e6005894e8ccb002c56a464580162afa321c00b18d119060058bfc8c77002c59f462780162baa312c00b1475188e0058ae28c43002c652461f80162ef2303c00b197d17fe0058cde8bf3002c66c45ed801633ba2f3c00b183d175e0058cfa8b9f002c60a45cd80162de22e5c00b183516fe0058c0c8b77002c60245b58016308a2c7c00b151d160e0058c748af7002c665456b80162b2a2b0c00b169115660058cd28a8f002c5b2454180162da229ec00b15fd14ee0058b5a8a6f002c5584533801631fa298c00b17e114b60058c8a8a57002c649452580162c82288c00b18b514360058c3e89eb002c61944e1801630b226cc00b17c113560058c488997002c5cd44c780162f12262c00b1795130e0058bb28983002c53d44bf80162e2a25dc00b18ad128e0058c5e8937002c550449580163142241c00b0a7910f60058a64884f002c659441980162e9a20bc00b196d0ee60058cba86c3002c67c435f80162f4a1a9c00b19cd0ce60058a2a865f002c675432780162b72191c00b198d046e0058cac817f002c64240a5817e3344052938d176902fe052811b176902960058cd30c3602fc5a58323159a029490f8549199202242b08c40814b02fc5a580a521f23342052c00b064602fc5a58cd30c364dd49cc8045014a194c6b540a580162b345a58cd3005212643c28cc9014a02247254323a8561c644ec8144817f0c8c66880bf00410c8e0058cd30c3617849e787851fbe17442a48cc8862705bc1b582068237002c669862f0f0a34d497d811b1696242c0af85e121fa53ec7ef94e70bfa1e942e8972b279e3f9c24d8cc885db068c0c340bf8016334c30d80bf180e15449cc93cf02be1d9c66842eb8cca10c216fc6e522910b0e37d948881ef18b407b42998bca081a09cce4f039e3c82059c0b3027259d2145c7930da21eca13ec7d9009a162a13bc5df0c5e0c72056c7b70f7202b2138cf3f1e6e11947a1426180de114a127c61b2a31090e15084c0844f002c63f8799191d0896005836f178901560058055199d087636a93e483bf002c14c41a18016454463a41778f0a1c64572971a82df1c54833906b0f5243aa0b4cfdf1fce1e94000411d8516089c08e84c308de422a08ec47b11c502a605a86a080cb002c3fc405b8016218c4278acb156202a45504021804208f402d94390f46047202dc02100ca016c1f183f7273205c40bb861b0b0a083c3b086310a860d4425e80ff251a185c16b91c10aed05463b38a8480b70084032939902ee4dd417981e100b6186c11295970e3227640a881690ec24f2c37180a7081a0a3a0b4c5e5256a07f4371828e82a32f64613873b187504f69d093ee812b179404a405b80b60192099c00b1329019603285850217002c3eb406580420f8ca949370804300840859439019a07849cc806517e90336066810a826316f48e39120822358a43df410b8222002c08541118042044400580210f4630142ff8c748177002c05d41118222047600580bb151e580456a41118016015665f96011809008601080550221044e1c6835e8223002c010810b8b0a34b43eb4055a76e0b0a010c055278e008202ac00b0ea62ff45478bf10542243c60d861d00aa4c1a00ec00b003903369cc815f07e22462010c05b004101960af876680b74e6402ac15f0045008600589950041008e2b685bd283500860058aeb22a216f448887e5092a2a8200ec7d518fd00660058860802f0c0c47e88ff21fa218c19187c8801704cc00582f70af5002e00b86250d2a005c01085b50c4a019400e8019001618ec5938b45291e04f440f8b4311921cbc16f871a8043005c312806500321a5425f4017803a) (q (ReplayFast.packedGroup 6 0x50941a691dd009248fc94b89a30d2e2e440b38f4286e318c4265433187e6132c07bc54901ed0c6e0c19676857b0af418d809d16d90c6e26587cf173257541fc818b28d22e441ec8778857b2e6415e8af0813b0c6c57884cb0f9e02545ca85d10c5a0cc40dd809d17250cc62658b910f0a1d4c87085e117310c6e26587cf29da3fe45c981bb0f090c1631787cf0c320cc215ec56d09961f3c2ea82bd172606ec5c8831b09ed05e6179822305e605e4123c25f0149088e0bc86d31f52587c7d14179824a0e441cb8c6d014a4edc3698be702f22e441ef9525075a31c20bcc0210ec21e1401686e318de17849c3411b823605e41798132843b00043c8802c8367084c8668375034505f625f800f09b105e608d82f10a6e126c0bc856b05e6505c3134179803255ea0bac3db285e0ae200cc2f3081a006417882f3081a1a5429b849b0c4e0e1c1d194970879035610882d52bea035208dc24702364944320411b848e0bdc3e882470236106417b83b90c86077c0dd862116a644f208dc2470c860f7417b83b90e06077c27a807d0e32037431d811b070e405208dc4f5048e077c17b83b90c861c0c03e871901ba18ec007864107c205e4111817d02ea046c310838f03223d9cb0d94410799046e12381df07c205e4111815f0452180427a82f70772190c381807d0e32037431d842706e20ab414f919d00a6244412888af043a521408d84170366052409f81c083670c1c147417989ea091c0ef82f70772190c381807d0e32037431d842706e20f741f080c10286051c09d80d70bc605040bc83f50612467448988531142241c1828789053e4d3408d83d1200e1124b86851a82f3190c1ee84f50366188206ed451074605e43d1814301ba5a7c1e6d00720160a221dfc3e32d561e147c242478c8a091c34a4263a23e53c2123c6430816103432284f5079a091c31d839b0176066cb559142848f003c320862d0c8a0efc1ae890b1222244c87e886510a64e541318621048e066a1e6c6452abe10621dfc0c101964564213435b8c520d663679396843f12f42a18631050a087c28e433f8a86186420a91d086071d940638ba285b7400c98c8284851b241411d8075049109662e4830284ab19ec44786e683fb19a477241e18422144a0dcc619284906260c48c6b0e1632d20c4c7030e0231920a5c703172d036e380870317d9034e12c8c1c808f2e743858bcc804f492c08f802705e20b6c179804707ee0b8c06d80d304260f3410881c3240e1e7a069c3bf079a42fc0c481b90012052c1e683bf037200246828f6b0dba1b8c22380d30a92542a0dccf0703710626108821309e207f40f081891e0e09520c4c615077e182c30183cd01e2566c2a495c90a2e121c923818881b7011c17982e305b60bc4013861504260efc30583cd0c22085410883f701b642fc27885b700ea142c01296152b36113c055930f1a0a0786055825481b7011c17982e305b60bc401383cd01b6481c0f0859d05b60f3490382f305c60bc40138615077e182c28b828d01a607f2146c65328e5078630a860b0c0618442d7850b2c2a02ac3718d050cae07f206dc78d04260efc1e6821101e201c427885ab0b420c1c06d814ba532561206dc60b0c2a145c68280da808f0bcc17182db05e2009c30a8213079a084407883f7008e492c1bd837d00e2070c3c685ab2c2616840a580db842207842a480da83c34ebc26c414b83c202acb5284a91a85011e17182db05e2009c1098211008e13c40fe83a5029507f6108852509b2372426a414b804e0bcc17882db05c6011c108821309e207f430a80f10296095411a80690146010c8b585490e9a1c640c442559aca33f46b083591a99052e10782110156359467e8d4d03aa295458d8aef16062c5429a814a83fb084459180a518962f8c1c58d52831308446bf95092aaa00b46948188808f011c1d280ab0c2a182c30180d30a9253ccae440d38d123592023c3a503c1009e02383a3004e0bcc2068018804f034c6b68047004e0bcc3718d790c16180c16d840d1ac219640fb85e103fe07f46a6884119fa34f4000828d06b5034e023860b0c06142c206865a808f009c1df83f705e2011c179840f01a6194c06dc6e31aca35d43d58d7881a734cc17982f1008e148c013820f042203c42b4811f01b6034c26c849b097e13840a5c0c70abd034e107860306e2078437d80d32a1e523206dc11f0c2a084c1df8603079a08540a5833f0b2256148c5820909fe36c43504047842a084c08f8025004e0efc10783cd01e20b6c1798409008e034ca8796bd007e46e419f825507ca0dc469483610a5a036c2bd4255841e543c8dc96bd0c0608449e791a50dc61c64016838303ea5b0c1c086c90311011e08f80270c060f3410880f1008e0bcc204845507ca4f3c8d28255005a114c1e3827d0cd219cc90391b90e2e5b0c0c4cc4503122f7222ac1e11a0a052ca2992d2808f08541098025008e011468082f3081209541f2c4950936128c29a8d7084ab180c8d283c70401009e10982bf05e20b6c17182f3004e03fa0dccd0120163412013c213042a08bc22a81cd0c06009c01c82550d2a10346b28cfd1b0606e46b042558c06126c29b862706e21c1437d8623085258f20f0cd0126ee34120dcc6af2265045e1e7956b067d00462b58665001e57b42c7400f83c20044a7f94ad001e) (ReplayFast.packedGroup 6 0x1440da80510c6e02c42904051882e012c02891f10816487a028c04b082e153c3a6925d29fe0924028800f07c2060c120871901d605ec75484a51ba905ee0758ae529ba3ab2028d4ad04e208440258417078218dc8cc92ed0a0a10240c5874d24ba53fc12480cf001e0f840c180510086101c0e4405181d6153c0c1878502f61b6c34c836b00a109c6108804b082e0f0431b919925da1414204818b24ba52b4a7f964b04e2102c21342718e9a0924334842f0bfa186c32885ad0d720f840c1817b04823c820bdc0eb0306033c20a906f04e203242ee816502f5105620a8f2b1e6a11c479944a58192537220ac4151e7a1164797441588ca1052138cd4704e1105e20b8a5f009611562a48350882f012c92e823d082e47c42a782f8882f012c97686372332105c2068427809618dc10886ba882f012c92e823d081e1f3c17c417b82f62ee220ac45b1e591026326859686df153c8f892208097003ca56804b29fe0dbc29e84a50c3d0f9676291e51c9502be388868d015d012e02584c329fe34d42b040c98192032c011404ba4a202ec1fc94ff0c6e10f49a7823d295a466407886450cca062c34f85370936012c12e42a58e060a943e0403187be019c018405d8e465174ad491af00ba2472018c62d00610ade36e82b70dc50f367b78e9f039e3d121d4c38f08c23a421c7c37105ca11dc22f8e8085cb11ec23c82e486e32004b63847d08ce42821b0c5fd202d0d66014929685830b042bc917f12790c6e7ab831b1c8d0cc622884490bd50c6e0e78f1a83bb1e7c000807b8f2201ea0e9c80303a6073c0ee8f5483a7390c0e98e34858315e4160846f08ae3a02160ce7508c641e215ec5d502f508fe3348d36832f0af460e819719ee08fc87c80ce857b065c67b823f019e0d842e4800f179a57540c593d3123a2054afd8cb5271e31640f48176832f08fc067819719c20af460e800f10d22f3215ec19719c208fca7680ce832f0fd40cb839d295a307418492b712160d746464197847e033c16083610316575460e819319ee029415e8bcd0c364e640af831b02ee1544014819719190c6e11f80cf05820d8405282bd179a4e640af8399063633b4aef93a510290c6e11f80cf06c2062caea8c1d032633dc1f980f685830b0460e80a507b25644728882a858302940078bcd057b08fcaf080ce848f49440bb423f86c2091c0529439179a08fc67093b706da307211fc361048e0294a1c823f1799091e1b08247179a4e640af915112223234432945718b1091e18a82c1048e0af2160c0a5072e3162123c3a1048d0af61108ce0847f0f7c97d890b022243f467b93fd29fe3072111d43900fa033a0bbc1771522088c53386272baa062c11f85d502f62b5a11fc177152252b419687910446299c2e481771522003c53e890107362a8a111c1771522003c53e86272baa062ca7f8751065905de15e8a670c4e08fc18a822314fa186c010832d0c5e17849e787851fbe57b42e88ad715be12141d081b105320dac0bb42bd857a0cb42b2823e857b08fc31382bd039a0c5426d939926ea057c0228311058216e42ef87850ca62b7c7e984a70dc611b47f343118ae60612160c6270c5e08fca7d93ec857b08fc145c3152d0908fe1458ad7014a189ca768223047e299a145c0a51566538c199423fa87229f2111c3df06de1efc052890b220643f419993fd15ad05ee1c9828a8063082c3808030813b058c16094d88047008c0d6809d15e20c540c187850baa135a04ec1ad099602745b693b7172605ecacf877d171d05ee5cc81ad013a2db426593b717260bf40bd91ef02ff062caea4023835a02745b684cb00462bc49db85e1172614e45cc402382fe02745b684cb004652b42ef8b93047e2e52011c023035905fe0d68315013a2db4265817f295a17845c98af103061e4c0b38f492c863d1a0bfc223173a06b45cc862902fe2bc4011c1671732008c0d6417f835a02745b684cb276e17945c98b95071a05fa111c4cb04462bc42f082bc844707340d68315063506b6265809d16da2e440d68b990c5257540c5879106222e4c0dd87cf173a1b3c04e8b6d2666088a188c4cb013a2db45c881ad17321e4431495d503160d620d6c1ad172a02745b684cb295a2e4ca7f8af12baa062c1f083f90ba608fc207838705171e4c1f6857d27f60ea447e423f8ba602745b684cb0f9e2e741c9828b044708f45c741ad813a2db426594ad172618cc2ef831d172e06b43e78b9d0e321e4c3808fef047a493c3a641ad899615247ee417b813a2db42658399071a2bc49db8b92827b1784242409d89960dc4578809d173a04f453690ff171e0fdc0bd83a116fa1b4c11183e106120c1c6bd8d791fce06b48ba83110d4505ee265837115e202745c987932c0257b40008b9917221b9441685e106620e8c8a49146827b04f404e8b9c827b0dc4578813d074e0f4c31683d917220bc41d18b8f2666247c8ad838f1732246411f87e102be062c0bd8b92871f132c316837115e20bc45c79333123a440c31785e1281a13a45cb413d827a2e5c31696ad05e22e3a09ec3f3099618641b88af10aba4f3c09e8b9886e30dc41f984cb21f22e6407bc5df01ed0dc61b890f917310dc6265809d173a2e541b886d106a218b49df8b93079a2e5c1c786fb1bd61eea1e6c6d10a4e158a1c7c1cd099618642a184bd23a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6438c932b0e16391c02982931fc9032e08d800f0b9e0cbc0b48327049603e424a80bf04a6032c1ea82a105660b4442641698486037639b8169065e08cc18a824b0e020ccc05f8719092a0f7406e853b06870e6c80a433382d208cc18a82f1049508ce0b4832f0e6e1c04119416982d20d0c39b82338e3205120b4c61b2232033c0b493750182003c1a187bb1226440c429823315122fac1ee942705e22fda119d4ed066604f20b4c34304661eec297812526ea0304007861b0e6e083c4858913220622843f3858727ce12e42f990fd06a24e5409e8bdb0dc618c4a7395a129260ccc3c6802d266e05a2119c34307c6003c092861b18220fcc31686310f76242c1a5910121fa148c119945b01e21c7c210851c8697244c3f393e718990d0e380870319050b6e2a1833f25aa0b6ca6b4319a1da43d43d290e0857b0eb40ce42a794e203245d7429f893e544a120c44108762a2a11cc1d3019d08868bd838106fa01e40ac81c283d707ac29e816d0ac107ae0b38165098502c607580b11d9106760ce8bc303d62dcc2638221175a08e42e481cd07c241c41fc95d506a2090406a87db1741035606a82d50e3a20e2120c39b170908e60f58b73098e57540c5819d17862be49db813d0f220d6a110c19d178608842b28af88443131c1ec81eb16e606745e193b7027a1efc9c483fa83d706745e181eb2c0204f20f5c19d17860fccad090f9123a43f457c9103033a2f0c3c88001099624649f687bf22d2057c5d683d3068506762638221178218640ce813d03d61efc3dd915107a61bec5d68309073a150ca12821ba6724bc20cec4c70436178457c819d29da2dca0f5c19d098e086c2f08af916e653b409e85b91222440c11c828110ca1f941998387175a09043da8b8507b20ea40f54221833a131c10d85e115f22dcca76813d0442440c11c833305371034b424239833a131c10d85e115f22dcca76813d07ea242c88192b706660bec5d683992cfd086e10d8239178e131cba78bc10e0203ac38c84a51d8108e665784c68437131c317940d178206745b9821b121608868ce8b948437131c31793d129f50676a56813d29fe2be4263819babaa053e0c582bc827b04f42fc819b0f9e4f6c2b380fd283a178430d814f1699066e09e8cdb24a2302463c833505e2327a0a7cd35176d04f62fc813d176e003c60483e30c364dd45678c7907ba053c66d90ff193e0d441fb8631033621ec078819d19aa553415393c9016e1c7caa4419d8c36083cba78543097a521c07e419b8bf20d4463c83dd26ea03040078c0907c6186c9cc882b1062213c8818923120e5484a2d829f19aa1c7c35a828d29ad053e9e385f8827b0f7c567813d19aa40a4411882710a6245c18c8cdb029e0bcc64f414f959e13bc63c413d827a053c604413d8bf204f469a8b4c829f0eb42fc413d8c6604f407e4109842e0904a6c40fd884a1e4466b40118022001a07dc0bb000d012e0258055800e01542e6829b275e03e408d4055800e01542df80bb044216ea02ac00701760154340816b0c0d0156b0b800701f203c405d813316a644dc0cd8055219e109a003c4c10472163c00383930cc9001e00385850472163c2608679029e04242b540078472163c260832d000e1c4c2b54007833a0d2c3c8862b0cf2046cad093af0666247c07e80fb103e456ca0f800707b614da0ced6010cc905ae89c8108829f08e42c7836d0981001e1ce83f50612062c1bd837f0d8e597410d815f02d6053c4d18007255620440ce4393a7aa4ff211cc3b905e6191411c8393123908e6afd823887af0f842a543b9821602641c9891d2666046a1c9d3d30981017619a805c871f1784657435f8f9e02521a9c61f04d2106219ec01d0c0d0c86159939310990a6e3c9861e82f704940bd424787ae0c82121c2f70131042e3148238817b02f41e8404b8096042a0bdc0c902f614b211cc04b06590656298800f004505762dd800f0985043e0bd80cb001e172a04cc38f06a602642a0810f29da16d2087c38f06a6043c04c85410eee012c2eb410f814a02642a0838f06a60e4c08780990a820e3c1a9818b032206542da833d0bad043e05d8177071e0d4c0ae85d7047216d49a7810f28ce0ee4251826920923e2a11cc0990a820e3ca76835282bb02641c78585047207140ae42398176091a04cc23902ee1a542068098847308e41dc852b071e0d4c26d80a505360d7c1ef820b0485136e1d180988537026414d83a301490a6e1ec838f06a60bf418a8099070e50ac34d868b0c7d08e615f811a813302640998176813314ac1c783530132175c9cb891d22061a4c0cb942b25f60d7a04cc11b09b602640bb80f909d1026626d80f10a560f7415082390b6a08341c7835305361c7c86881970d164674489890b10a64e4c15c80a501a202641af429b8a560e3c1a9945b1242217414d84a289d353fc2da44db809616d41c7961706a50ea61498324871f0e3c05287d103750e3e3e883150d2a077c0bb43718b7a2402172c371071e0b941d48e7e89af2f640b68b6a899719b44a644a7a9564aaa213c583233a15ea20ac415082f0e641cb8524882b14341cd8560881316ec26c83950cfd05a63c2816884e3186425e9084836b06d43818701185106d60cb870b185d05ee0bd862301a213020bdc0cb018e1312058c4a529ba031c5e0405187f2) (ReplayFast.packedGroup 6 0x152148c46300a90a3623080548517117c02a428388ba015213ac45b00a9099e22c805484cb115c02a425188fa0152125c47b00a908fe23b805484731b5c02a42258da201520fdc5bd0449032e00780ca815f04940fd40978c6a02ba017c02f012d08de0f887f6819b0afc06641178782045a119c3f1075d08c62ef860c845318a416c4161a9fe0582101c46b00a9079e2e9805481c3345c5b540898112015201ac0cf0a86079c39b803507da4dd406780e12732057c30d8203217a0ef2101c4bd2e9e4dd40709399008a186c1f1820f06a209c40ab85eb0476521c146811f229e480c1ac942483cf00d400793c7166608c458940358406033c9ba80e12732011430d820f2e9e150c25e822906a2079c52e85eb006a521c1a38b3684534dd406780e10c3642f4016974f0b724e640af8225923244841d388af27d1080e9ba80cf01c24f1c067939902be003c5aa8b132e9e0fcc0f385df077900d602a85350e4600d4368827517d21c8cb0288f111e6440c42b907101e20b3c1d587be81b71c641208ec101a7036c06941fb86060324632409581760f841d187cf081e0f0c09280950a9e049405d943901d6197470c81fb2b0902563e7809507c20e8c20783c304360154b2782f32c12153c65785e1047e1044a3e82c083c7197c1ac41a9853e0a9a0cec2090392033a0a4c2030471051615b811d823a12dc02a413d8a4e0152094c0550d063ef2084c40d0211027601184e10b06027433e410b8f220cb2084c1830f0a10540f58f28811b023402a4105896a0b9402a40fd89620b0402a408183c6015202dc0bb000d00462118054800f016c1fa8007001e163c008839d06124adc485808080b7016c3329395123a440c040c35d0a6d016e316810b0b1d004600880fd0c8a14dc2b582a107aa001c007858f07de020404c820d07ea0f8c33c849b072e094cb2c805305220bec18086230df61c1c37e83570c3a151496a82651ef60304241805b114e212442c826681fb02041798098810315ac040843d07320f6480a849a81031cdc3e8808081bb0a5c333884f1091032e08d8531019616fc1ee82a4819714c415082bf0e6e0f8c10782f90f4650ac33f85cb0d16014c8ce82511222244c1eb88af10a622840af85f7120e521402a80c10bce153422282290c0247c40e082e9055902fe298820f09b202fc0dd87a305e61d5c3b6811b05ee19fc2ea82a10b1e0e6c3ed890f0bce172c30e8128817f046c29882a10b76019405f942b00a6172a05fc3d50b1e02c4333885312264542058c0c122b2043a031c0bb016216ec2c180630506046c15083ef01f20b24a71885881630e5c031c0b10176018c27040b1824a003c05884d5071a03ec28640b1816234b420a40b1801e049407d406389b20834286831707aa0fcc08d82a100c5024629984e106ca160a040c007083e004200bc3990b921e44314801680ab02fc048819d29be02c406595d50c66015406780810909032e06580bf00aa0244084819c81970374048819d01960db409e40dd817e0154048819d29be2c2a040c5eb295a1684040813c817f209c48b809125f60672058c091033a015469a853a80bb0a8c333405580ba015405880bf0bc2197406e813d01fa0e8c082882d01010416371914681fb0154b4240dd87ea0e849b881b1235a0eec103837b0292590205fc0550516015407e80b100aa33248b98c6e816302fc06e80b100aa03f463740dd80aa0a2a058c0dd05ee017402a80b1020a037404887c703390416048819d0e26313a06ec2f305ee017402a80dd0162041407e8c388163024431785e1299202c2082c055020a03f60dd80fc820b02440ce83db158a32546008cc5018e54bc1f782a101f220ac417884f1012217a06ec05d00aa0fe41d9946919862b14a3a8c94817f0e3c02ec05500ba1a54193405d80aa0bdc2ac405580ba024405f87cf01ba0bdc02a40dd8122067402e80bf0f9e0f7c09e94ff022217b205fc0dd29fe19c4048819d017e57540c58750817f02440ce94ff00ba04f404c80bf0bda58a489e40dd81ba1f4402e813d0122067407e862f0bc212141c98c1081bb0174048819d07be04f40658c172bfa5484544890b05e243f4a1a40cb81220e4c0ce405d80ba032c3e793b7020a03745f58091033a0db40a28a3102d61aaa0a2c3f32bfa00c2082c091033a287c608816b06da330a06ec09126f60672065c05d01220674197937b017d017602e80cb295a173c19c8091033a0db40b58322819701742f6805d0122032c2e781a901ba041407d40dd81220892065c091033a0db489c832280bb02440ce86190f9e150c9db93cf0196049417880dd19562894609805d19e103769d993ef123a0244683819c81974edc3e78091033a032c5448c172a3e2faa065c2bd0123032c30e942b01ba05140108091005905160a280dd0196079e1a8974f0bd605a631783f507c621f49cc861d041e150c25e8271069a521c188823b073a5a5a0a2c0cb01ba003c09e80fd0c5e12142f0814517d62c2c3c981e6828b04f41f580cb01ba03f431784850bc216e49cc815f0c5a08dc1188b2a81bb032ca15824b092a0c9c05d83bf04a602fa065c0cb278e037464380cb01ba33b40b48adf26ea4e6402295970e321c2c62980a71c8e021c5ae9439028905a6065937501ba049417b8ced190e2ae40a182a118a6)) (q (ReplayFast.packedGroup 6 0x1384150800b045a34b40be84d50416031c190400b8036138426c811b01f20fbc10682a1003a016c1ec805d05e60bdc00583a1013a083c30e83e3019a4564016937104aa1d5c2e0400b862a1354005838d2cb1007600d805b062a046c03284e101261a9c10683ef00c60e8400e800b2cda24749fe406380b6024c031825e813b138425f80c704323a9a049c11b00ca1384150801b00b60f641168d2d02fa0074105939312160d72032c01b00b6046c17982f700ca53fc01680931a5a0c541cb83b7003a09a43ca903f230a5d82049c11b07421df400e406580b61a9c12983150236550c41591030341006e02e80930c3a4c1c049805b00ba057c00d85250cfa094c08d83d922b20304333948110a1006e02d801b062a069c3c285ef1fbd006e17b8093001e016c18a82f30d52126424683e300ba1874115811b013a0194206840122b221f411d91f9003602fc1d2401b8aae03e47118d311dea006c35a81d70e1e246c780847f21ed027620b805a80cb356c26c806501d9024e02d83150212024c18b84be8127024c02d825300b619f418a85d50139024e02d83d9062a046c02e82f701265adc7bd80af1c6e575cb0681eb1e2902560638094815f04b405784bf012a1382057c0870cfa14f404ac6672afe523a049c05b062a017417b85570156024c71b937d03d638ca049c08b0112149202dc2f700b6024c08d82f305ee14342b080871a6a025426180f92a8620bc40480c281270bdc057811b019a00b402e8ecf22b2003c2dd80f90b7618b408d858305420bcc17b8545097a18d40498e0a815f046c17b80fb098614342c1948f0542207488088572a8616ec1fc86391a5a442c1438606812b34d40ae405d817602bc08d82f7012a03ac02e80c5081a016c064878528ea3b8c1cb8582818b02bc02e809505ee03ac02d80c9059902ee057811b00ba51d427040af80ba025406487cf05ee571a04ac2f7278e016c1f196ab001e02bc067809507421e147d480631f0902569e38095023502be17b93c700b6046c02e82f3039a02bc07c80bb0186021c39384e08187003c09781350182148cb74848d0d52386205dc11b2ce22012057c1cd05ee4f1c02d811b001e085c0ca80bf021e05f4204815d00ca16fc04383d504d2037204ac0bb00ba51d4299877d0b05018630d81e880bb02bc04a805d019e02bc17b852d09761894150808707e2058400785cb041a03e4aa1805b105620bc2bd884f2cda2024425885d072a094c1ea82b505fe0c04097826d053a0a5c9078687018a030c135806082c334d4262405d815e0a0405d852d097615ec150825307aa05840bd84c50cce082c42693930bfe34b402e85ca82c315ec25d852d05e60bdc1f180cd2d5600b40b085ff0d6616a20b0c3e32d5612ec296857b04a60bcc17b93710eae1da43c28161047240c2140c095015f0bcc08d80af278e2e8a0f4c02127ae00b2057c217015d025617b93c701d61f3c65781e91a6a033c2f08095005a1e141f88ef32c420a7a0f4c7cf03d2033c04a968483d34f1c17b80eb0f9e3b249e38b87195e16e43e7922107e2153c17982f705ea57540c582c310b60a040f442c3a0e203c4aea87cf278e2e1c0118caf0a9e0bdc907825d0e3e0f141b794ad037648bc0168baf05861dba17acb87010e073401183f116ea03e4aa1882f10ba483c12e871f078a4b940dd96070d520bd471440af85ee03ac17980af0b12046a121c549088a14620efc3732cb901f61ed946280bf01f417b868b24a2017c298811b0d62026202fc11b00fa0bdc34583dd0f82026492881df00be0fbc19741ad8d82409a02fc09901961a742e585cd0a62017c489407d80fa090a098c1310f7d01f60ef831524a201f408d83390e0614c40d6833da7aa517219cc11b00fa07cc92887c1121643f419c945d0a610ce608d83f100fa07cc08d87c124a20cbe48590fd0cee517426c42a78cf654d203ec07d03bd07e609e82250e8d07ce1ef83dd004501863928060833315247614019803206640ff8549081a19720ccc1ff065e1b8c0cc81f305d20b3c7ec41f3833207cc00c83a303f24e64aea83a1070e089419c862d0f5e2e0c1538c3686732dac5ec82a7a26e24443f282cf0f6906660f98019065e0e8caea83a1014a06645f195ed1895066600c83a3065e066431786e3074208e415390590dca482c7f342a7803206642fe840d27ad06660ff8019033210348024199865e1b8c00c81f32baa0e840ff802d10820a9c0cc879121b10666153804b044a08e40cc8c4a866708940bb432f803207fc65740db81d6036a0e0c1c11f863f641338fb4864f0c9c15f82d91f950c9e7d9823f1f610c8e1018fcc86073f8c7de82d91fd507060e0829305b23eba0e0cfc104ea3eca081d5c90a920702025c239044a2f8a00cc3a10032001c1d181de80330e8c7a5804b06460c0c00c811b2a7215ba025c3a306460c0c0fc8019023654e4134804b2dd2003c08180650f0a48dc07c8f1080970494025432387460cf47a58f60862f557c27043038746143427084d506ba242c87e83032bda1362181d4ff272e144202ac47300a90ba636a805485cb11d402a42d988e20152045c08b00a90b462948054859f174402a42c98a6a0152160c46f00a90afe2368054857b11e402a42b78b8e0152153c5c500a90a9623480548547119c02a429388ca) (q (ReplayFast.packedGroup 6 0x2dec106862d27fa21bc1188bbf05f61b8c0088239073a086c849406585ee00ec0cb803300be30bc032840d07e2024464880830bbe178437180110472033c1cd808d20ae3de4734408380be0bdc01983f101223244317803b0aa20d840418329019e34d401140838c5e020ca7f81f317e61efc316890b21fa4e54a7393f1190102469f781fb123a057c881939903e61efa032c2f7185e00ec02f855100664f6c2dc83f10e32065c0328c81037602943c29151072e43c483990d312220e8426688af05ba033a032c3910f26510c480862d00460d3c5f940639d36431c14890b08077494402f86190aa202449e7942b05ee0bc46f48039097a1034371803b00c625c4017920300c90246928809d0122103402f86190aa20bdc1788631097a02545b38b2300520434371835100c60d3406c802e812b017c17b942b012202bc04e840d0c32154405f80bb18422f8c04a802904720f2205fc05f0c320d242dc942b0aa20bdc1788bd1171a00a41cd86e306a208e404681211b96018c1388e690df6480c8e2868e81770f6c0ef40af97e60eb4011409da8560bdc04e942b05ee43e45bd80950f220dc204ecb13271a2c0204acb1307362f8a048cde900bd00ee5f18c5d271a2e32019c2f705e2017c01d840d006630d4635809504720d7404882cf122232e43f287ad0f6a1e343c9839b072e329c5a084f90149025604a8277197202461ee835d2276024204ac3dd0aa2065c8ce890b21fa024465c862f0bbe0ca45d4893902be05941e580ce812356843bc817f17fd019606f818e8067494402f82f1006601945eb8be5282e0f745fa83430445019602f803b081600cc9b98147028604ec17882f72856062438c840d2892019461286d3209e1c7c28d917b26a20a22032c05f0066512401d840b26e6051c09d82f105ee50ac0c4861b24a21034202806518621b4ca0b904f192e1c7ca1c872b0662146a032c3dd233a345c48589130e3e43f43f3851b29ce07e4222878d0ec208843314033a4a200ec17b805f05e207cc032818901220fcc68b871f00662e8c011919d0e42244c5d287e7012500ce17882f70312017ca78890b122643f43f395a10066319463380938e9a07e2019c2f105ee0624a78890b21fa4ff402f8551081a024c0198ca081270344ace409197ae2f945fc8b6f0da6467406882631216244c126813d21fa1f9c1d893ef0e821dfc5fd4065a4a20bc40328be500460eb402f4065a4a2017c01d840d05ee0bc4381809117ae2dbc369913d12261f9c3a0871f00c90246381805f03e637ac3e0408f85ee0196ba7824926a2018e02f855d05e2535c09f8249097a45ec02d82568077017c6f482f705e21c640c48ff0805f453c96a401b85ee006c00387cf278e153c017803b2baa062c7ee832d03e61de201dc2f70036001c017835f0076033c17980650bbe018c196406585ee006c657800680c7018c87c8064807700bc17b801b000e153c31893c70f9e0bcc1d994c9097a00ec3a782491c16121c419403b8c320cfcb1e8487050900be17b801b000e1f3c6f482f70036001c2a793c70f9e03ac01786cb0ebe00ec04780cf0126024453b839b07910246067808d0156024404a8e7109a239da04ac4cf09a63a2a048c0cf011a02ac0488e1d099a386a049c085005d023e3aa82f70036001c2a787cf244219741b792e50bc2023a048c0ab019e0234710403b81d62a4c5359045153900be17b801b000e4f1c07587cf005e2a4c5358a9d01a24de400d82f7153a001c9e38a6b152603441798a9505421bec3a7809102ea0594067402f85ee006c00387cf0a9e00bc3b794bf012202ac17992210cba0dbc972917b2a565754831944d0075024617b801b000e153c3e792210cba0dbc97294bf0bc251f2017c23905ee006c00387cf278e153c0498095155a1d3c07587370122439c7768e9f005e0ac484c86a5206502560f980eb000e02ac32e81f50bc208e4aea832d1dda015c120409385ee006c00387cf01263de411c80112131024e17b801b000e4f1c04a802304160bcc3a7809307e203ac2a787cf0472439c003809d011a033c32e85e101220cb42648228813b3a242688e1e812b1d3c17b801b000e1f3c11c870b21cd024e0758aa514de2aec38580d104723baa048c239219501ce2b28ab480cb2a0c3a18a8a80c743e4540405d8eb6400c2c9405b8d4a063c1bc9166803b398429f401b80163dd402e400b8236016c18a801b003a002c03182a100ca08b4a7f8d2d032a089c299809110d6218c12340658236018c150824500b60194011816b0a610196031805d00b6002c1da861d260e057c1cb93ea80c7017402d83150016006c03180730742007452740638016007402d831500ba018c049806500e71514b5b406580ba046c02d801d00ca002c17982f7062a0254a9c827900e6400c99082950eda155c0458e5a812b02542b78532812b0f6404e80950c3d02761f483368127046c03283d90c3a4c1c8ac815f01820e5c18f8325284614ca032c3150d2218741f1822b0f0a36a2031c00b05e6003c1db806304160d4c6af4063803653fc005805b07b2046c0318533044e0fa427d4063801e002c00e805b07b2046c179806306a6187c1f482fd07124e4cb368847109a216414b8667024e0972031c05b07b2007406382b310aa1fa49c8400b803a006c02d83d90236) (ReplayFast.packedGroup 6 0x2f44d1839d000e006c0a3819d0bca033c6ff8ae50bc5051e1ce83e1061256120a1c0070376052c09f80568163001c38c8ae5016101b6036975e81c3462497840b18162194c070413fa48a030a05ec0070376006c18483f5073a0f8409f80bd0c06193c32883d105520c1c00d811d05f21d7415d40bd87c20e741fa83090036001c09f871915ca35fc1e880bd2ac6132c0a140bd86120f841fa83d1073a051c33584cb083a0b4c30282ab0c6202f20a5c01b060d051e18483e107ea0f4400d839d22d2050e16982f8827f00b43db956b06821c6457287911fde132c3c0405d800e186c007939926ea50e40af80cf027e07ec02e832d150e42f41a88126827f001ca1c80cf278e05dc30d90f9065a42f411280070c3642f438c8ae50dc63f92093c20f07c20ab405a954c81bb0374093413b8c324b5a070c0e1027642bc13290c282770afc13a90a281c3424c83d828d210502c609d80b101c20a4c83d413ba11a435413a90a8826b0b241688196826304c4151805520f904c674282671cf5049e0939082825f166498e412d8a0617aa095c6510885049e85182831d1504861608e4681bb037413282911ced037683d82c11d05015e02b8653038101f606e807d1c7a0afc722407d849601f2089ce2f051a38aa03ecfb5058201f2087c3970f9904360868265052239ea086ce85058241f2084c109021a0a4c1528e92821b3a0c12890a882133a5c86a82a3215d03ee7278fbd05063f2207ccea3216a0a0c84d400380061c043818c7a81e303c48468251212503c6172805521a902f605e861681db03b47418e9304ce39da076c0ed211a0a8c83d40ed80aa0a0c85440e5833a1f6408e40e18162424a06fc2a51c81011e02380230e0a052a06ec07d1c8103660b2816716e1035e72182931c7d034686d824b21810336066909121820b0474a40cd819a422415e8e7a819b080c02a8e8e812b391404a8e428197079c7f140c780361b8a062cfd70582393a01dc3030ca20c9c01d40c3aebe4ae431e405780ae030c7da82651f85030e15f828d1f5d02fe31c914080bf017c00340b185b2099c85740ad8a62006c05f801b0d2a10342028531015a046c1508099016210dc2e640b18a620a8406585bb07aa0ae442687230ffe044c2fa80b0817f1c0c04c40b1846616fa056c125018e02c42e6405d8baa13aa02cc1831e7d015e7df8fb104ea3f32017c02f00b2033ca15853d0cfa0f6c928867f00ae151a02cc02f0a8e19f402c867d07c6033c30e83dd27be04c202cc02f000e151c29e80c70f6203ec2b0402f819e37a4019802d0f9e00bc05280cf0a8600d430c879100b234349d794e711e203c448e828529ae10e438f8d0714a22bbc89686d3209e0b2409586fb284a16f419d4059abaa1f3c052803515da294ca8f8b04805f00cc0178133000d00be01a80cf0c3218c42a191a5005e08f4178805d23a220cc6e1805903fa47f48ec80ad251a009c272402f819e18642a18de9234a00d40c580a5018600cc0179071067e1bec02c897103fa1e6c1249027017e121c41980c10c521d2c062875115e503163ff87230e6a3852017c5430c3201748e8802f043e0924b5187fa818700b45978b3d24a20cd458740bf8a8618648d280bf00e20784138815b018603940e140c38c3210a42bb80592c7902960528b67013200d458083df271a1de40bf8b12814b026431780cf0c32029458982112baa52b413b8b5506a21e4c00082df0b42169c95c81c1266a195a052c099006a2c041ef897f02d602943df836d1216594c5aa40bf8a8618c430c878b043e121ca1240538156014a05dc15b2c3502be2ef8102813b3a7c16c8e7a812b0b6471e40538dc6014a047ce951d3e0a4c742408dac9605ba041c0011ae61ea43d38fd880430084016407d9f9a0b947d8405380a638f472282751c7d019e11c8e4480cb18c43c5930923ad016e0e0804d0855014e0298fb505063f0a029c2a505ca3eba01dcfb506463f62019c03b00a600cc033919b0076019c369807d00a61c0c02d9251006601942ed8b7480cb00ec02987030105014e029802300b600ec928807d17da0cf4019405380b600ec03e806700660bdc02f82f107c64dcc09d8143028e1c8c0d58c7b07ea014c9ec9449081a0194900825722f61b0c37991d680cb146c032917b245e095a03ec03b0e0201f4041c05f07c64dcc0a381430276019c17b805b0e320bc49ec9449080a1034029828f0dc64804249407d80761c0403386d3006607cca9086851225019e17b805b036a00ec928803300be019c04183dd0542509c0609375066a2dac03e8bdc8107213442990fd12264674a2e8bdc80cf0bdc02d81b500764944019805f18522f5403385db03e608949cc94490bbe057c0fd8c2a80b700ec92880332856016c0418023067a2f52041c05b285607cc02f803b24a200cc3818723220e1d04112827701c244f4485833521fa578c5ef405b80be016c6f4406580ca033c14c820704021b8c17486530fb2431474c82c12129016e02f86190aba103417b82f1010600bc09d8143097a535c142805b24021fba041c08f00bd01967d38e4903aa3d62029c0d700be4e6410782f1059609bc309832a80770bdc032803b032e00cc15080530e164674489885300fa017c1ee82b901824dd45c68253014a0f8448590fd0e320fc43908bd124a2)))) (q (q (ReplayFast.packedGroup 6 0x77e127802483af09f401241c38e9a00920d5c5c30049069e1d68024834b140401241a38b1600920d0c24900490676142802483370c740124029805200920cacde90049064e3378024832357240124189a73200920c2d4d7004905fe967802482fb4f3c012417ba6e600920bad2c7004905c643b802482d7197c0124163a34a00920b0c83300490576317802482b7192401241558c8e00920a7c5e10049052e2ef8024828f18c401241438bca009209ec633004904de2ad8024826b155401241338a920092098c5430049049e32e8024824b196c012411b8cb20092088c6570049042e32a80248207194401240f58c9a0092074c61b0049035e30c802481870af486a40c1ae9e009205bc0b701823a3415f8e9c81830b9416090c8816f425c73c824b210d02b614682a51d1902a601285430c621e2c1718248813b4744012408188aa009202fc0c30049015e9f9802480a7487c012404b826a027404840458966020201ad23d00124be2012c0ad00bd000e00d8039024a003c0569375273203040af8025006a015c001802d056e01140c981e5103202ac4048e35026e054c3fd80530269011602b80ad004a000c00d8035024a00b415b8039001e049405586e3009617ac748400380ae02b4012801b0072049400780d701561b8c0548125015600d401c8e3503220494055803919fe4e649ba80450c36083c07a871901d2391c05b8103000503d605586e31c8a33fc317805301ea195c7208595057e4a1471e40f599fe138c27693370129014e05586e31c8a014c71f84ed051a390206bc12500ae02b49cc895326ea18bc012861b003600e41f1820f0dc633fc72280f501ae141c32b40f58c36083c2cf859700a6139c21f40a980963912030c4cb2af9015e02b8125005a02b49cc815f03f5015e056861b21790096056939926ea011430d812507c6083c030943900424f3c0b884e30ec218bc20684050bc204ac0038ecb0d6e02d40d28025040e01bc1b58056807302b403f81252732186c085803500c200849e7865301ea044420181ef0042186c9e780610c96194c9cc817128724dd41f1820f2e9e00e4aa68351015104460858035024a01fc010861b279e018432980f50c964dd49cc804509c650e41f1820f040e069405a80390256101435b410b8c36022485e810b0f3e049410e410b8112021c0e693752732011430d812507c6003c10783f50216177c0168111081e192408d8309070a132c8b4826f0681046e0228185095647e40ab815506f65bec1bb861722ea1bdc4474111839a057c1ce878523f2005c0c98f5a82173bfc044401797b20f6400b41038c5e4dd49cc80450c36083c30b8127062103d601083a124fd02b600d8132813b04f409a817681330854036c2130049001e00385e1006606c404c839f2b7e081c036946c8133001c2f0974f006606c41d08207235a59a4a36861b07c62a62003c033000e006c04c811b29fe43fc056409384a2015484c4073813a3a52027c59d01f900c6018801b02ed00c61ef80910e02548448590fd0062345c0278073295a02c45428a7f282e008a039c09107be1c0468b9521122222bc48590fd00e65ab42f89433150e53fc06785d502ca15fa039c07307da5742039cab7047a2a1a027c8bd065900c639b803100e6042c3cf804e80e71c7c04883df2a42244c3f380910e02024c003403180621c8c38f809107be548448987e712221f943808217000e024c19680b101ea033c081823d00e5040e12c8a8481eb02c419680910e021cdc00393b70f2203ac38c8241009e129c777403181220fcc01840518a1e142c028409181222a2c31680f5158e017453b810315a24f549ca410381ea02c456340f581ea033c08195e114ed040e00380911516186c07a80cf07e60e649cc815f2d620cb4081817707b20d0c54e41038f9e002ca0e40f5862a0244545800701ea2b441d0878500360f643df890b21fa040c53b802115ca1c642f08e6f29cd040e00380f515a20f641d087bf122222bc48590fd07ea0c540488a8b042e448c19685e1036246b410394e7007e1e3417640f5812257b4545409182222b44a56832d02062b1c07a80908223040c56380f5019e0e2c17e800f14ee058c9f54103800e02c456880f50336033a07ac007001e29dc1ef93b729fe2b44088832c81231594067402381220cb40a18a8102062aa407a802306da008c00381431502040c55483f30c5a051c48590fd0f921e340988aa72bc2295c2f081b10742068c33040f581220cb400381431502040c55483f30c5a051c48590fd0f921e3448887e50c364dd49cc804501ea1e140a5814f0bc24f3c1d08312829f052c55380070c5e295c188830f0b62177c11c8a92829706c48fc40f580ba1bd407a4147800e4bec8a88023154e01741ce80f5060a06fc6ca82f8820718b408193fc8287001ca5694ff2baa2aa40a78a5682630f9c1fc83f515022aa431687930f92040e48e9103000e4efc8a892fb14ae2a9ca1c80228123001c04883a707e61de40bf8a8081c31e7c08580008017154c2a7800b000d02f60478e95010a04c203ac07501f9013e572804e816302c49a38309073a0f84b6083d68163006c1838007017a090c05840c382065a843a640b18376006c18483e106a2031c38c8ae5016235fc061917522f502f6184839d07c202f40708142817b) (q (ReplayFast.packedGroup 6 0x16c00384390075016e02d8f79093a0282072c0e507460a6a072c15701ca035c0aa81e081cb053c1048207035e055c0b98215028205349e180e500e5055e0a782070412016c3c2814d0fb2082c0224155829e03040a78209040e06bc0b9821502820534072d3c301ca01140818506829b053c09980a12cf10506300808102f904f62b885ea826f1d54900412b8dc646f434b81aa822700cc0164109899605ba07cc11d0706416a076c105095e01340f140df81da06740d080b71f9a037c8b840ed832a4b840d040b781da0a441258fc2815b0f7c50a409d9cf6092c84c407ba99603e203bc16516e1009601980aa8013002405b917d00c6167c0844009816e45f4031859f001206fc0db802500ee053c019933900f6022c0c483d71a8d00963ec82370a3e01340a080e3004901ee0318009037a053c019818b02be01ec04e808902ca059c53581df152d027638f80630b3e053c0d080ce80f701ecad48b0280f70224ad48a7e80ef044c03d8f3505223ce2031c077016e002404e917d035a4ce41eb878500c501de05b8077034202b2012d401004902b605b807722fa0b14031409d83e217aa03dc11303da092c7984077a67e48c41fe83c7030a476406b858080c7018c7e282a51c95002605b917d0012167c04a80ad016e01ec004859f029e02b401980b722fa48b42068077003602743c2833300c502763c283e480ef0844026933927860d14499842d0139002605b812b00ee002425e82c4813b0fe41f096dc801302b405b8009107201ea004c0ad016e002403dc43128020272004c0b703ee04ac03b917d001212f499c83fd085e19a4472927b04ae01ea095c0b722fa035c1fe8431085e0b1400488390cda19a40fb87a124f6166c03d4077815a02dc03b883909f901de05b835103ee07748be93391a2a095c03b927b0cea19a48ec92970c2e04f400640ad816e45f499c84f300924d2c24084e7252e19b433491d92a560d440958d85250a04f447281c503ee01ec163825680f701ec056412b9b0a165a05bc03323be03f42cf802d25721e4405b4121ade6393a084ce4101db39141468e3e812b042404a80ed05223a7a084d0cb214a0a9474740ed851a025206ec16b02c5030e07681090186087c06e410981da030c0848e831d160a3474b41098212092c14890ae8213430c15290a281db030c72380ed02125bcc87382a5216903e607a81550fb2013427684df268204ac336812102ae053c2bb40ed826e030c07696f301f104de04281370dc504860268157222e3952061c0c30242391c1728fe482434b64061814d02423a2a0a6c0c305823f3a078c0d702625092061cd7f01e2089c0a681cf026202740dc8049042e4c940614217826206e425e80d7266e08620a6ce051bc21a5c0a641cf81e2073c162808521c9073e0e7800b01e21b8c84941cf9f6e0ff411380f1089e08a4a9587d9042e02147a081cf1ed908a604280c38186430a113c0f11cee3a5c10fc697085e1a5c21a809c81e303c473b821f1d2608fc7458ea1044304c4162414982624ae43ec8148843f087c2cf82210fb20c6c10b4221843e165468c8d7f03d5087e68c8d7f04320ff2078c24b01e2089c11083fd1afe087a110c2210496167c114820d1f9d08a63ec831a844f03c4110824b04a242ec09887d910150886128824b044242ec09882c521b908861258d7f042e08346fb8221044716540f542219afe085c10fc20d1bee086604e81eb00924a5c3368669061615da10bc0cf029e0ff2106d6f3032903c636580f10496420cb79909a840712847bc41f982860812089c1131c5907b6152828d1c5902b685b80ad21d50256859824b1d09024e04980951d0a0a2c7474095857a0a8c8524093a1823a5414890ac80ab025402a82e504a23eca039c0730126436c172909083d33f240f48275054a39ea095c12b0c2e5c8c08d41e99d3e0a0c84c407f80fe1bb412583cc80ab02547ec80551f6904ee101813a83631b8c3b4876b024d02860fc809b013e001c21c814f02ba07a42d781b102ba04440f484ad02d61b942d6409b800e10e40a7815d095207a438685ae80bf1b34461405b829e030201dc14f0381001e0a7815d000e016c0f681e90076083424b85ad19823f1201dc14f000e016c0f6815d022200ec0a7932b024d001e0f6814f00d601bc04d80070142070202dc14f0032017c01f8205013e016c2d592d90105016e04f92d90032027c0a7805a80bf07b40a78033014e12a402f41ed83da00cc10b80191f3907b61398033042e3f0c3d5814f0066085c02182191e6607b446181e9093a48fc855421982ba053c0198217008600640af958d03361af48554217808601bc15740a18b661ae40504203840608fc10c4203842e0a2c1019078842f087c840406d82ba085c03680f2843f099c850421982760a4c16c907483c71a5c0f1421781ae0854897420d829e017a105c5ab02dd0236362808c827704ec83f9077051a422a09dc13b213e09d485c413b84ca0afc8534025827600920dcc1b9004904ae09580248403090c012403b80760092057c0af004907e61af802480cb0194012401d803a00920ccc199004905a60b4802483eb09dc01241f385b600920c7c18f004907be8f9802483d709c4012417982f2009207bc0f70049078e0f1802483d30d8401241e5843e00920f0d3d70049) (ReplayFast.packedGroup 6 0x540d0819d00be002c0a5802700f9005600d81470066027c03b8177001a12f406b84450dc611441a88225069a08ec03a80151af202a200ac033003605dc1128595002a03340f390d880d348b4034844508a216941a8806c80d300cc91681a1033a5aa427880c50ae601a41a8913f012d03360198a5313ee00cc97d8a50813f00cc108969900fe038203ac0330f2601d469a8a5c80ff07d41a880d7097a165c060407d8066051c0fa84bd0262030403e90632da6068c705851500fd01f600d8033026212f406b81e52aaa521a013c1470066033425e80d7069a003407f802703d64cdc2b881a1022a027c216841b00f903360a384bd01ae0d34098820f0476047ca434045808a5bcc07e40c981fa04740648df51be64cda064c0c9266e34441728dd88193344c1728dda8043006c010406d81ae01b2062c0d7068d02e60068384816b006cb0f40a981ae03ca00ac5a30029029e00692528143052c6e3409f8262370a04ec13125a9025e0a59224812b006c5c64079801a01e2034c21300d1024e0408192811f0ffc06a408d801a05a202bc05726ca05ea042c167062a1e1400686fe81071244014407f8262052c06f407d829612f4098818f01fa025c371407780660382028c05100ed01ee01995d706cd01e6019922680eb00cc97a407387e603da034c7b70aea07aa01ac0c1019d002e0ae860f0f6e44fc2db40078066002c00380ab001700d4006806900e601a400580750dc63faa03ac03500d203d400685b906a21b2c03a81e91a4204b203ac2e5034901ce03d8073041a033a039c1391ebd01a601a80690d960254727800d0d960d44172824b211237f403a800d00e501d611185ea80d301a474f8075010a031473d407580d23a7c01a8d211d1e0d4403a810d0d2e01f203ac03501ae003403a40699fae01a403c82c11f7901e6148803506a21a5c04280791be201f600681a103d61b8c09e810680f3003404280d700eb04bc09240698582003404e806900e7033c3ec807e80d300d400685eb1c1a02541a88222806b01a404980cd006a01cc03a90cb057a3a7a03ac251047e3a3a039c093019a00d40688e94806b00d40ae810b01ae021201ac17f006901a696c807300ea436c0348e95054a05248564075a5b201d403c808f04a20a8c8594079829201ca03ad2d900e601a61108318805f0034017406580d201d2018c03114e500ae0158fd880c700f40e0405182ce05b457640478f221de40fd81d127f500f600685ea8077103408d402da1f2044a00fc05103190056a6280150ef5001e0168133005a04c401d8007003e080c094401f85d60c0a003c007007609841c1801f1ef20c0a00fc6690cea07fc00f403b86d600b601981950036049c0a1804b1fad001e0a7800703c210e41aa400d8066003400d82f880431b8c03e40198f22104a006c03b001a0bc4010400d803204c400c81950066035c01e800d028600ec00d840d0152018c0f981fd248e00b4130860908a500f60068143018d00b606b83f7001a00ec1f083a328d209ec0ad84bd22190066178801b001a050c025871901d600647e78ebb15ca03240cb82251fa617647e6401980361c6401d802d001a050c11e80db0032030c9c68046803300341fb96f328d207fc1b58f4b001a0fdca34801b0e32050c7f88ae513b206d40bc8239021d003601d801b00f200cc00c8021001a049c202840b005a03040b18601007a012c03280eb023208bc0d984dc80cb01e400d803b0142020a01ec00d02c6180c06081270816101401d80790066008400c809f007a02ccb3a8065016a05d499486c10119027e00680c1024e102c01d80790032027c0ba81712652037482d409f801a058c3018601024e102c202803b00f2006404f811905c60b540f783d109164ca405380f8813f027c0068163007601e4019801b20c6582405080b903de12b4901816a817301e4034800d02c600ec0198019013e582400d80a1024e10142058603024602e4223808da0b60b9c046409f818200340938405007601e40198019003608f4080809f0086028402580f90275020e03c80190076451c041964b25550036099800c814f08bc35a815903f100360d880c1001a01e4019850b00d23ffc0e0400d81ca01e401d80ed03820e0c0379245031a01e400c80330076006c053946d040a00341fa92f705de0be2076cf7900f1039603c850906d6039206ec01b0e321afc03c901b0076006407683f705ae1e7c265879b26d2067c06e8d7e81db00ec00d911c81cb3de40e040dd8d9206d2050d32906d648040f7408da0b6129c82e4079807600cc01080a1018201e40c8813303321804301811d020a10342248209040e054c0268363030e072c15482ac80f3051c01d80a101ba491404681110236142c206818d0412081c0a992b900f2409c0e586750cd218f43c1816e811b00ec06080a107fa047408180e5040e023481340e5814200ec1d188410f0a0c6206ec03b01820284082804501ba040c27982c5085e075c10483a111ca0c6206ec0c1014201140a3803b02361034104843326460422050c0a1007600cc10e80dd003604cc37140dd8076006c37184cb108212bc104804d01b9028601d801b018e122424780a109960512050c03b0066087204dc40d024d00ee00d803b0dc6006c01d809b0256070a02dc445026603b201dc14d01ca))) (q (ReplayFast.packedGroup 6 0x1d475e4007802e001c00581e7010e390a003c0170006072404d8007031a005c099850b0206021c05e400787f2063400281cd02c6020400f8505017d001600280070f0a000c00b800904b6392c0ed8f1c80130fd4b1894ad2d32063410881cd081a101c1b4809307a20b540104007800a52b4b4c818d0422000c0e683e1073a0c2408b82ad011e0a9c3514005804e000c0c48017000a001c004801316d61b4c0118e31016a38ba004c027000e175400180171e3238a4043802302962f643898bde800f009c0154005800e0fd4001801707c2268c1ce8309022e592cab7837f0c7a0014ab980231a1245d2003c39b000b009c00181891a6a2daa001c003010e079c00b800506a200440168cfd24ca0134a0087d9042e02da002c003010e079c00b8e428007005c01980070012003c0038009003202e42658309073a000c1f081cd2b4e45a490283412ebe53341ba8004801f0f841e786012ad602040148019073a018405c40098062002400b87851c95001e0e6800f03065a640e68153031a01c400381c7073a044c1f0800f0076592c01b4007800e005c019c14b00b5001eb4c8153031a01c40078007002e073401987f70072031c022859f00a900e60e681c7027e031c0314033801e00c60e68182800f07340038183002e00c2003c017000e00c60048e4e800f001c018839d039a569c8c89699003100c600380330072001c0e6805f07c2593cad39205004e005c03a807d00623ac471081d51dc100ce01e80ca800f010401993230196005c003859f01f5010601980cb0082031c4f585a1000d01060198087002e0e1c0638e9f007f021c0f38225047202b404a4033802e073401987f7035500ce00b8033009a06aa019c1cd1caa0282015c00301b1005e0e6804f0056014c021803f0066005c4d180192c36052c02c4017804e010c015803f03120124029804100f2052c0898fe70da6005a019c043005600fc0c480490066012c03c804700a2015c1cd86d3081a41aa02bc027008600fc0c48033008e044c00bc759002d01460138f4721da1b4c26b4047807e00cc021802b008d012e01580430082011e4d180188083009c0c480430baa00ac0e680408067009c01f8189008617540158053039a052c019804180a23cfa019c1cd009e010c01f802b1346586c1f080530296011c02082e1068a0c343ce844b118617f4019404780860734027961b00a6052c01f804700de230c2fe803303b100fe02181cd00a601a402e803f11ee01dcbaf80af003100ae0158053009633043ba96b90401012e015879f0eea1e1402596f92ebd012e01587850f3e010c0e6806b26d6012c1eb402b80860734015807b008600ac00c841d0f0900ae01580530296015c02cc5b30b1a020a02bc04300a6073405d80968057014c0158785083a06dc1ce83e1039a000c02580a704fd014e0e680248033109401380188093009c0218d350025010e021800f0109010e0c681cd0086009447b823500a5010e0c6800f016600c4021805700fe3b02021c18d039a0094b4c805d11ee0fe4b18804b00860f5c41c823d040204dc0e1403b8612566c077402d805a393a01cc0d7009100b672096f31c85009e01d802d00e600ec01c81e7018e08947f582251fb25bcc013403b807200bc00680cf00e604c40638026807300e4006801a807301940e68003005a01cc0438095004a031c0334027844a022c7e6401d86a204c406b801d030a00e4063805900750076013801c80cb069c69a800d019d014e2148160809304d4029403b897a035c0a5800d02c200ec04880fd01924cdc0458cfd010e006a01dc161097a035c3f5820f01c60194a434039801a12f4078809d033a521c0248331013100ce0a3803a801300e400440038006002200dc01b01490076019801c812300cc20d408d8066006c06d408b85920022044c08b0011021e044800880ff00cc0d4407d8036034a03bc0331db501d6220800880db00cc07340698066123202fc03303010176019875c80b3006c8fe405780362762027c0332bad012e01996a4808f00cc051403180361c62011c0870011008600d803305f1004e00d8b7a8023048401040098012003406785d5003600cc0088009001a033c04881770e02008c3dd89110fca15f401880b10f0a351c00981fb02960cb2011c01b0066002404881770e02004400680cf01d2003c0c4805d02be1eec48887e50046052c196825902a1008e0c880108027003402c4011803600cc0bb8011044a00f4004800d0046033a008c01b006600440048177044a011c00996f30dc6006c019800900962b948614047806600440068009000e1684023818907c601740a98056808f006c0198177044a1b8c019800921de01a43c980b100610046019801b0012003406781770022079c371822521b50046019801b0012004c572803300120244008800d019e079c0618f792119002e0a3819a80130024005402b829606fc226402380660cb42e4879100563f7a004c033001200bc196803300460f740234009803600cc0bb80c102960d44112805f2de6002404680330296003406380ab00d20f84184839d083a086c0274069806600346a3806880135bcc0a580c7001101a6006878503063d0a02fc0330036052c00681bb000e06dc0df823b0306351c3718f44802b5a64108807e8017027c03b800d00d2) (q (ReplayFast.packedGroup 2 0x4006801b005e000c0a5822501162c0c01280c701123a22001c001001a00d2000c0070002052c089800509b90006003803d00125a6400385a100060624063800100161e9c01f400b810e005c7224009804e001c00280030312023400c814b0039001e01380050006062400b81cd03a6001c060806d0baa) (ReplayFast.packedGroup 0 0x1001a00bc0678015000200340678131004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36119 : (runProg 6 (evenMask 217) (s36119,get4 s36119 0) p36119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h86 h88 h96 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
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
  have good : Claims4 f s36119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7492,(R u1 Z3 1)⟩,⟨(R Z612 u80 80),(R Z4354 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5237,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 Z2316 109),(R Z6642 u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z146,Z3633,Z7742,Z146⟩,⟨Z988,(R Z4769 u86 86),Z988,Z988⟩,⟨Z1840,(R Z5450 u86 86),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3860,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1261 29),Z4917,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u62 Z2748 62),(R (R Z7075 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z507 u106 106),Z4107,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1410,(R Z5075 u84 84),Z1410,Z1410⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z6332 u16 16) u80 80),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7406 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7536 u58 58),(R u65 Z31 65)⟩,⟨Z715,Z4555,Z715,Z715⟩,⟨Z1712,Z5299,Z1712,Z1712⟩,⟨Z2382,Z6726,Z2382,Z2382⟩⟩,⟨⟨Z185,Z3675,Z7770,Z185⟩,⟨(R u29 Z1044 29),(R Z4794 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z6875 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3884,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1329 u58 58),(R Z4947 u84 84),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u103 Z2029 103),(R Z6026 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z2792 63),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z539,Z4155,Z539,Z539⟩,⟨(R u96 Z1445 96),Z5105,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,Z6374,Z2225,Z2225⟩,⟨(R Z3049 u124 124),(R (R Z7437 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7586,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4607,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z5348 u84 84),Z1789,Z1789⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6785 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3737,(R Z7802 u64 64),Z247⟩,⟨Z1161,Z4822,Z1161,Z1161⟩,⟨(R u109 Z1906 109),Z5594,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4002,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1355,Z4975,Z1355,Z1355⟩,⟨(R u103 Z2057 103),Z6178,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7278,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨(R u93 Z1488 93),Z5148,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),(R Z6448 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R Z7711 u64 64),(R u1 Z101 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4742,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1824,(R Z5418 u86 86),Z1824,Z1824⟩,⟨(R u49 Z2490 49),Z6812,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z3799,(R (R Z7831 u58 58) u64 64),Z288⟩,⟨(R u88 Z1183 88),Z4870,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1953,Z5676,Z1953,Z1953⟩,⟨(R (R Z2678 u84 84) u124 124),Z6987,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u42 Z466 42),Z4055,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1383,Z5024,Z1383,Z1383⟩,⟨Z2073,(R (R Z6298 u16 16) u80 80),Z2073,Z2073⟩,⟨Z2880,Z7309,Z2880,Z2880⟩⟩,⟨⟨Z585,(R Z4266 u84 84),Z585,Z585⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5203 u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2275,Z6552,Z2275,Z2275⟩,⟨Z3327,(R (R Z7472 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7500 u64 64),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4386,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1645 96),Z5248,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2320 109),(R Z6664 u58 58),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z159,Z3642,(R Z7747 u64 64),Z159⟩,⟨Z997,Z4774,Z997,Z997⟩,⟨Z1847,(R Z5475 u86 86),Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3868,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z4924,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2009 103),Z5986,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2753,Z7088,Z2753,Z2753⟩⟩,⟨⟨(R Z511 u106 106),Z4124,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1415,(R Z5082 u84 84),Z1415,Z1415⟩,⟨Z2198,(R (R Z6341 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7548,(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4568,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1751,(R (R Z5318 u84 84) u86 86),Z1751,Z1751⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z191 u84 84),Z3691,Z7777,(R Z191 u84 84)⟩,⟨(R u93 Z1088 93),(R Z4801 u86 86),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,Z5542,Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3975,Z357,Z357⟩,⟨Z1337,(R Z4954 u86 86),Z1337,Z1337⟩,⟨Z2043,Z6062,Z2043,Z2043⟩,⟨(R Z2810 u39 39),(R Z7245 u58 58),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z544,Z4172,Z544,Z544⟩,⟨(R u29 Z1469 29),Z5111,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2234,(R Z6389 u58 58),Z2234,Z2234⟩,⟨(R u60 Z3062 60),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R Z7611 u64 64),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4679,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1798 103),(R Z5358 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2467,(R (R Z6789 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z262,Z3759,Z7806,Z262⟩,⟨(R Z1169 u24 24),Z4832,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1927,Z5613,Z1927,Z1927⟩,⟨(R u113 Z2617 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z398 88),Z4016,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1359,Z4986,Z1359,Z1359⟩,⟨(R u103 Z2061 103),(R Z6224 u58 58),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,(R Z7292 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z563,Z4219,Z563,Z563⟩,⟨(R u93 Z1492 93),Z5159,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2252 60),Z6506,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7718,(R u65 Z115 65)⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨Z1828,(R Z5426 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z6833,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3818,(R Z7839 u64 64),(R Z296 u86 86)⟩,⟨Z1190,Z4890,Z1190,Z1190⟩,⟨Z1961,Z5755,Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z7011,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,(R Z4064 u86 86),Z476,Z476⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨Z2082,(R (R Z6310 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u88 Z2884 88),(R Z7376 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4280 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5210 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6572,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3337,(R (R Z7477 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7517,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5268,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),(R Z6688 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z164,Z3649,(R Z7753 u64 64),Z164⟩,⟨Z1004,Z4780,Z1004,Z1004⟩,⟨Z1851,(R Z5495 u86 86),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6863,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3876,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1293 93),Z4932,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2016 103),Z5998,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R Z7104 u58 58),Z2772,Z2772⟩⟩,⟨⟨Z518,Z4134,Z518,Z518⟩,⟨(R u60 Z1422 60),(R Z5089 u86 86),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2212,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2212,Z2212⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7416 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7554 u58 58),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4573,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u106 106),(R Z5331 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6761 u58 58),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3712,(R Z7784 u58 58),(R u1 Z195 1)⟩,⟨Z1114,(R Z4808 u86 86),Z1114,Z1114⟩,⟨Z1867,Z5553,Z1867,Z1867⟩,⟨(R u49 Z2589 49),Z6927,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3983,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1344,(R Z4961 u86 86),Z1344,Z1344⟩,⟨Z2047,(R (R Z6112 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z7257,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z548,(R Z4190 u84 84),Z548,Z548⟩,⟨(R u29 Z1474 29),Z5121,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z6406,Z2238,Z2238⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3530,(R Z7629 u64 64),Z87⟩,⟨Z883,Z4733,Z883,Z883⟩,⟨(R u103 Z1809 103),(R Z5377 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2475,Z6793,Z2475,Z2475⟩⟩,⟨⟨Z267,Z3763,(R Z7815 u58 58),Z267⟩,⟨(R Z1173 u24 24),Z4840,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,Z5639,Z1940,Z1940⟩,⟨(R u60 Z2645 60),Z6952,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4031,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨(R u103 Z2065 103),Z6238,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2871,(R (R Z7298 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z568,Z4232,Z568,Z568⟩,⟨(R u93 Z1499 93),Z5179,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z6524 u58 58),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7464 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R Z7730 u58 58),(R u65 Z125 65)⟩,⟨Z959,Z4755,Z959,Z959⟩,⟨Z1832,(R Z5434 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2510 113),Z6840,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3826,(R (R Z7847 u58 58) u64 64),Z300⟩,⟨(R u96 (R u88 Z1235 88) 96),(R Z4906 u86 86),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z1967,Z5775,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7030 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,⟨Z1396,Z5060,Z1396,Z1396⟩,⟨(R u109 Z2121 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z7397 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z595,(R Z4318 u86 86),Z595,Z595⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5217 u86 86),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2302 45),(R Z6598 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,Z7524,(R u65 Z27 65)⟩,⟨(R Z692 u16 16),Z4493,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5279,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3668,(R Z7758 u64 64),Z172⟩,⟨(R Z1011 u24 24),(R Z4787 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1855,Z5515,Z1855,Z1855⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3880,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1310,(R Z4940 u84 84),Z1310,Z1310⟩,⟨(R u103 Z2025 103),Z6012,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7195 u16 16) u80 80),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,⟨(R u60 Z1429 60),(R Z5096 u86 86),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2220,Z6360,Z2220,Z2220⟩,⟨(R u63 Z3018 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7581,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4600,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R Z5342 u84 84),Z1765,Z1765⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7797,(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),Z4816,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,(R Z3992 u86 86),Z380,Z380⟩,⟨Z1350,Z4969,Z1350,Z1350⟩,⟨(R Z2051 u39 39),Z6128,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,Z7266,Z2841,Z2841⟩⟩,⟨⟨Z555,(R Z4196 u86 86),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5129,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,Z7705,(R u1 Z91 1)⟩,⟨Z906,Z4737,Z906,Z906⟩,⟨Z1820,(R Z5386 u84 84),Z1820,Z1820⟩,⟨(R Z2484 u80 80),Z6801,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z277,Z3773,Z7821,Z277⟩,⟨(R u88 Z1179 88),Z4859,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1948 u46 46),Z5667,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2651,(R Z6956 u58 58),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5015,Z1376,Z1376⟩,⟨Z2069,Z6288,Z2069,Z2069⟩,⟨(R u88 Z2876 88),(R (R Z7303 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z575,Z4240,Z575,Z575⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5195 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2260,Z6538,Z2260,Z2260⟩,⟨Z3320,(R (R Z7468 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,Z7735,(R u65 Z129 65)⟩,⟨(R Z983 u84 84),Z4762,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1836,(R Z5444 u86 86),Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z6846,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3841,Z308,Z308⟩,⟨(R u88 (R (R Z1250 u84 84) u86 86) 88),Z4911,(R u88 (R (R Z1250 u84 84) u86 86) 88),(R u88 (R (R Z1250 u84 84) u86 86) 88)⟩,⟨Z1972,Z5807,Z1972,Z1972⟩,⟨Z2731,(R (R Z7069 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨(R u42 Z2151 42),(R (R Z6326 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2928 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z605,(R Z4334 u86 86),Z605,Z605⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5226,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6620 u58 58),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3373,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7494,(R u1 Z4 1)⟩,⟨(R Z613 u80 80),(R Z4355 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1639 96),Z5241,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2317 109),(R Z6644 u58 58),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z147,Z3635,Z7743,Z147⟩,⟨Z991,Z4770,Z991,Z991⟩,⟨Z1843,(R Z5464 u86 86),Z1843,Z1843⟩,⟨(R u113 Z2519 113),Z6851,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3861,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1266 29),(R Z4921 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2004 103),Z5976,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2749 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4108,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1411,(R Z5076 u84 84),Z1411,Z1411⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z6334 u16 16) u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7407 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7537,(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4556,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u42 Z1723 42),Z5303,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u45 Z2383 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3677,Z7771,(R Z188 u84 84)⟩,⟨(R u29 Z1051 29),(R Z4795 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z5526,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3885,Z347,Z347⟩,⟨(R Z1330 u58 58),(R Z4948 u84 84),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2030,(R (R Z6042 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u63 Z2796 63),Z7205,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,⟨(R u96 Z1451 96),Z5106,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,Z6378,Z2229,Z2229⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7587 u64 64),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),(R Z5353 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6786 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z250,Z3738,Z7803,Z250⟩,⟨Z1164,Z4826,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5608,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2614 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4011,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,Z4981,Z1356,Z1356⟩,⟨(R u103 Z2058 103),Z6182,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7280 u58 58),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z560,Z4213,Z560,Z560⟩,⟨(R u93 Z1489 93),Z5151,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2249,Z6494,Z2249,Z2249⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7712,(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4745,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,(R Z5419 u86 86),Z1825,Z1825⟩,⟨(R u49 Z2494 49),Z6813,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z291,Z3800,(R Z7832 u64 64),Z291⟩,⟨(R u88 Z1184 88),Z4871,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6989 u58 58),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,⟨Z1384,Z5025,Z1384,Z1384⟩,⟨Z2074,(R (R Z6300 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u88 Z2881 88),Z7314,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4275 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5204 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨Z2277,(R Z6558 u58 58),Z2277,Z2277⟩,⟨Z3331,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7513,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4388,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5252,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u109 Z2321 109),Z6666,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z160,Z3644,Z7748,Z160⟩,⟨Z998,Z4775,Z998,Z998⟩,⟨Z1848,(R Z5476 u86 86),Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R u93 Z1286 93),Z4927,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2010 103),Z5988,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2754 62),Z7096,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z512,(R Z4126 u84 84),Z512,Z512⟩,⟨Z1416,(R Z5083 u84 84),Z1416,Z1416⟩,⟨Z2199,(R (R Z6342 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7412 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R Z7549 u58 58),(R u1 Z37 1)⟩,⟨Z722,Z4569,Z722,Z722⟩,⟨Z1754,(R (R Z5321 u84 84) u86 86),Z1754,Z1754⟩,⟨(R u45 Z2395 45),Z6755,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3707,(R Z7779 u58 58),(R Z192 u84 84)⟩,⟨(R Z1091 u86 86),(R Z4803 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6903,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3976,Z360,Z360⟩,⟨Z1341,(R Z4956 u86 86),Z1341,Z1341⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u103 Z2816 103),Z7248,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z545,Z4174,Z545,Z545⟩,⟨(R u29 Z1470 29),Z5115,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R Z6392 u58 58),Z2235,Z2235⟩,⟨(R u60 Z3072 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,Z7612,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4680,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5359 u84 84),Z1799,Z1799⟩,⟨Z2469,(R (R (R Z6790 u16 16) u58 58) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z263,Z3760,(R Z7807 u64 64),Z263⟩,⟨(R Z1170 u24 24),Z4833,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,Z5620,Z1930,Z1930⟩,⟨Z2628,Z6946,Z2628,Z2628⟩⟩,⟨⟨(R Z401 u80 80),Z4027,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,Z4987,Z1360,Z1360⟩,⟨(R u103 Z2062 103),Z6226,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R (R Z7293 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z564,Z4220,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5160,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u42 Z2253 42),Z6510,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R Z7720 u58 58),(R u65 Z116 65)⟩,⟨Z942,(R Z4752 u84 84),Z942,Z942⟩,⟨Z1829,(R Z5427 u86 86),Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z6834,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3820,(R Z7840 u58 58),(R Z297 u86 86)⟩,⟨Z1192,Z4894,Z1192,Z1192⟩,⟨Z1962,Z5756,Z1962,Z1962⟩,⟨(R u49 Z2693 49),Z7022,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u42 Z477 42),Z4065,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1391,(R Z5057 u84 84),Z1391,Z1391⟩,⟨Z2083,(R (R Z6312 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u88 Z2885 88),Z7381,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4296 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5212 u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6578,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3339,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R Z7519 u58 58),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4451,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5271,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2325 109),(R Z6692 u58 58),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z165,Z3651,Z7754,Z165⟩,⟨Z1005,(R (R Z4784 u84 84) u86 86),Z1005,Z1005⟩,⟨Z1852,(R Z5499 u86 86),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6864,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3877,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1304,Z4933,Z1304,Z1304⟩,⟨(R u103 Z2021 103),Z6000,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2781 u126 126),(R (R Z7173 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,⟨(R u60 Z1423 60),(R Z5090 u86 86),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7556 u64 64),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z4575,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1761,(R Z5335 u84 84),Z1761,Z1761⟩,⟨(R u109 Z2412 109),(R Z6763 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R Z7786 u64 64),(R u65 Z221 65)⟩,⟨(R Z1116 u24 24),(R Z4809 u86 86),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z5554,Z1868,Z1868⟩,⟨(R u49 Z2590 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3984,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1347,(R Z4962 u86 86),Z1347,Z1347⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨(R u103 Z2832 103),Z7258,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,(R Z4192 u84 84),Z550,Z550⟩,⟨(R u29 Z1475 29),Z5122,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,Z6408,Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7632 u64 64),Z88⟩,⟨Z894,Z4734,Z894,Z894⟩,⟨Z1815,(R Z5378 u84 84),Z1815,Z1815⟩,⟨Z2478,Z6795,Z2478,Z2478⟩⟩,⟨⟨Z269,Z3764,(R (R Z7816 u58 58) u64 64),Z269⟩,⟨(R u88 Z1175 88),Z4843,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,Z5643,Z1943,Z1943⟩,⟨(R u60 Z2646 60),Z6953,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨(R u103 Z2066 103),Z6250,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2872,(R (R Z7299 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z569,Z4235,Z569,Z569⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨(R u42 Z2257 42),(R Z6532 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3317,(R (R (R Z7465 u16 16) u58 58) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R (R Z7731 u58 58) u64 64),(R u65 Z126 65)⟩,⟨Z960,Z4756,Z960,Z960⟩,⟨Z1833,(R Z5437 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z6841,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z302,Z3827,(R Z7851 u64 64),Z302⟩,⟨(R u96 (R u88 Z1236 88) 96),Z4907,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R (R Z7035 u58 58) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨Z1400,Z5063,Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2916 u58 58) u61 61),(R (R Z7398 u16 16) u80 80),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z4322 u86 86),Z599,Z599⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5218 u86 86),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2303 45),Z6606,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R (R Z7484 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,Z7525,(R u65 Z28 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4495,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2359 109),Z6721,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3671,(R Z7762 u64 64),Z176⟩,⟨(R Z1014 u24 24),(R Z4789 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1856,Z5516,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z6871 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1318,(R Z4942 u84 84),Z1318,Z1318⟩,⟨(R u103 Z2026 103),(R Z6018 u58 58),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7197 u16 16) u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z533,Z4151,Z533,Z533⟩,⟨(R u60 Z1433 60),(R Z5097 u86 86),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2222,Z6362,Z2222,Z2222⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7582,(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4601,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1786 u39 39),(R Z5343 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,(R (R Z6782 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7798,(R u65 Z233 65)⟩,⟨Z1120,Z4817,Z1120,Z1120⟩,⟨(R Z1894 u39 39),Z5577,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3994,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1351,Z4970,Z1351,Z1351⟩,⟨(R Z2053 u39 39),Z6146,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2843,(R Z7271 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z556,Z4198,Z556,Z556⟩,⟨(R u93 Z1485 93),Z5132,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2243 42),Z6432,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,Z7706,(R u1 Z92 1)⟩,⟨Z907,Z4738,Z907,Z907⟩,⟨Z1821,(R Z5403 u84 84),Z1821,Z1821⟩,⟨(R Z2485 u80 80),(R Z6805 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z282,Z3774,(R Z7822 u64 64),Z282⟩,⟨(R u88 Z1180 88),Z4862,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1949 u46 46),Z5668,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2675 u124 124),(R Z6958 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5016,Z1380,Z1380⟩,⟨Z2070,(R (R Z6294 u16 16) u80 80),Z2070,Z2070⟩,⟨Z2877,(R (R (R Z7304 u16 16) u58 58) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z579,(R (R Z4254 u84 84) u86 86),Z579,Z579⟩,⟨(R u29 Z1508 29),(R Z5198 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2261 60),Z6540,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3321,(R (R Z7469 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7736,(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z4763,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,(R Z5445 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨Z1254,Z4912,Z1254,Z1254⟩,⟨Z1973,Z5853,Z1973,Z1973⟩,⟨Z2734,(R (R Z7071 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4103,Z499,Z499⟩,⟨Z1407,Z5069,Z1407,Z1407⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6328 u16 16) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u113 Z2933 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z606,(R Z4336 u86 86),Z606,Z606⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2313 109),Z6624,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3392,Z7495,(R u1 Z12 1)⟩,⟨(R Z614 u80 80),(R Z4356 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5242,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u109 Z2318 109),Z6656,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z148,Z3639,(R Z7745 u58 58),Z148⟩,⟨Z992,Z4771,Z992,Z992⟩,⟨Z1845,(R Z5468 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2521 113),(R Z6855 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨(R u29 Z1267 29),(R Z4922 u86 86),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2007 103),Z5978,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2750,(R (R Z7080 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z509 u106 106),Z4122,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1412,(R Z5078 u84 84),Z1412,Z1412⟩,⟨Z2189,(R (R (R Z6338 u16 16) u58 58) u80 80),Z2189,Z2189⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7408 u16 16) u58 58) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7538 u64 64),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4565,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,(R (R Z5313 u84 84) u86 86),Z1735,Z1735⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6735,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z189,Z3689,(R Z7775 u64 64),Z189⟩,⟨(R u29 Z1057 29),(R Z4799 u86 86),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1861,Z5527,Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R Z1333 u58 58),(R Z4952 u86 86),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2041,(R (R Z6044 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u63 Z2802 63),Z7208,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,⟨(R (R Z1463 u84 84) u124 124),Z5109,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨(R u60 Z3060 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7589,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4675,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1796 103),(R Z5354 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6787 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z259,Z3756,Z7804,Z259⟩,⟨Z1165,Z4828,Z1165,Z1165⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5611,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2615 113),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z392,Z4012,Z392,Z392⟩,⟨Z1357,Z4982,Z1357,Z1357⟩,⟨(R u103 Z2059 103),Z6190,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7282 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5152,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),Z6496,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7458 u16 16) u58 58) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7714,(R u1 Z103 1)⟩,⟨(R Z934 u86 86),Z4746,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1826,(R Z5422 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2497 49),(R Z6817 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3813,(R Z7834 u58 58),(R Z294 u86 86)⟩,⟨Z1186,Z4872,Z1186,Z1186⟩,⟨Z1956,Z5694,Z1956,Z1956⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6991 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4061 u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1385,Z5042,Z1385,Z1385⟩,⟨Z2075,(R (R Z6306 u16 16) u80 80),Z2075,Z2075⟩,⟨(R u88 Z2882 88),Z7318,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4276 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5208 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2286,Z6564,Z2286,Z2286⟩,⟨Z3333,(R (R Z7474 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7515,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4398,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5253,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u109 Z2322 109),(R Z6670 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z161,Z3645,Z7749,Z161⟩,⟨Z999,Z4778,Z999,Z999⟩,⟨Z1849,(R Z5477 u86 86),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6861,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3874,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z4928,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2011 103),Z5992,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2757,Z7099,Z2757,Z2757⟩⟩,⟨⟨Z513,(R Z4130 u86 86),Z513,Z513⟩,⟨(R u60 Z1417 60),(R Z5084 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R (R Z6344 u16 16) u80 80),Z2209,Z2209⟩,⟨Z2999,(R (R Z7414 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7550,(R u1 Z38 1)⟩,⟨Z724,Z4571,Z724,Z724⟩,⟨Z1757,(R (R Z5322 u84 84) u86 86),Z1757,Z1757⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6756,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z193 u84 84),Z3708,(R Z7781 u64 64),(R Z193 u84 84)⟩,⟨Z1102,(R Z4804 u86 86),Z1102,Z1102⟩,⟨Z1865,Z5546,Z1865,Z1865⟩,⟨(R u49 Z2587 49),Z6912,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z366,Z3979,Z366,Z366⟩,⟨Z1342,(R Z4957 u86 86),Z1342,Z1342⟩,⟨Z2045,Z6078,Z2045,Z2045⟩,⟨(R u103 Z2819 103),Z7250,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z546,Z4175,Z546,Z546⟩,⟨(R u29 Z1471 29),Z5117,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2236,(R Z6398 u64 64),Z2236,Z2236⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7618,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4694,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5373 u84 84),Z1800,Z1800⟩,⟨Z2472,(R (R Z6791 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z264,Z3761,(R Z7809 u58 58),Z264⟩,⟨(R Z1171 u24 24),Z4834,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1936,Z5621,Z1936,Z1936⟩,⟨(R u60 Z2633 60),Z6949,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨(R u103 Z2063 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2869,(R (R Z7294 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z565,Z4229,Z565,Z565⟩,⟨(R u93 Z1494 93),Z5161,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6516,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7462 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z7722 u64 64),(R u65 Z117 65)⟩,⟨Z943,(R Z4753 u86 86),Z943,Z943⟩,⟨Z1830,(R Z5431 u86 86),Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R Z6838 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3823,(R (R Z7841 u58 58) u64 64),(R Z298 u86 86)⟩,⟨Z1193,Z4904,Z1193,Z1193⟩,⟨Z1963,Z5757,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R Z7026 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4069,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1394,(R Z5058 u86 86),Z1394,Z1394⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u88 Z2886 88),Z7383,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z593,(R Z4298 u84 84),Z593,Z593⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5213 u86 86),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2293 u124 124),Z6580,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,(R (R (R Z7480 u16 16) u58 58) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z7520,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4452,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5272,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z166,Z3653,Z7755,Z166⟩,⟨Z1009,(R Z4785 u84 84),Z1009,Z1009⟩,⟨Z1853,Z5511,Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z6868 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3878,Z340,Z340⟩,⟨Z1307,(R (R Z4937 u84 84) u86 86),Z1307,Z1307⟩,⟨(R u103 Z2022 103),Z6006,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7188 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,⟨Z1427,(R Z5092 u86 86),Z1427,Z1427⟩,⟨Z2217,Z6352,Z2217,Z2217⟩,⟨(R u60 Z3009 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7560 u64 64),(R u1 Z42 1)⟩,⟨Z767,Z4576,Z767,Z767⟩,⟨(R Z1762 u106 106),(R Z5336 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7790 u64 64),(R u65 Z226 65)⟩,⟨(R Z1117 u24 24),Z4813,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,Z5555,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3986 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1348,Z4966,Z1348,Z1348⟩,⟨Z2049,Z6120,Z2049,Z2049⟩,⟨(R Z2835 u127 127),Z7259,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z551,(R Z4194 u86 86),Z551,Z551⟩,⟨(R u29 Z1477 29),Z5123,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z6410,Z2240,Z2240⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,Z7690,(R u1 Z89 1)⟩,⟨Z895,(R Z4735 u84 84),Z895,Z895⟩,⟨Z1818,(R Z5384 u84 84),Z1818,Z1818⟩,⟨Z2482,Z6799,Z2482,Z2482⟩⟩,⟨⟨Z270,Z3765,Z7818,Z270⟩,⟨(R u88 Z1177 88),Z4844,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1945 u46 46),Z5663,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2647,Z6954,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1374,Z4998,Z1374,Z1374⟩,⟨Z2067,Z6270,Z2067,Z2067⟩,⟨(R u88 Z2873 88),(R (R Z7300 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z573,Z4238,Z573,Z573⟩,⟨(R u29 Z1505 29),(R (R Z5193 u84 84) u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6534,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3318,(R (R Z7466 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,Z7733,(R u65 Z127 65)⟩,⟨Z962,Z4758,Z962,Z962⟩,⟨Z1834,(R Z5438 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z6842,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z303,Z3829,(R (R Z7852 u58 58) u64 64),Z303⟩,⟨(R u88 Z1237 88),Z4908,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z4087,Z491,Z491⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨(R u109 Z2128 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z600,(R Z4331 u86 86),Z600,Z600⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5222,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2305 45),Z6608,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z7532,(R u65 Z29 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4498,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5281,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6723,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3672,(R (R Z7767 u58 58) u64 64),Z178⟩,⟨(R Z1015 u24 24),(R Z4790 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1857,Z5517,Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3882,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,(R Z4943 u84 84),Z1321,Z1321⟩,⟨(R u103 Z2027 103),(R Z6020 u58 58),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R (R Z7199 u16 16) u58 58) u80 80),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z536,Z4152,Z536,Z536⟩,⟨(R u96 Z1440 96),(R Z5098 u86 86),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7583,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1787 u39 39),(R Z5346 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7800 u58 58),(R u65 Z239 65)⟩,⟨(R Z1121 u24 24),Z4820,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5592,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,Z3996,Z383,Z383⟩,⟨Z1353,Z4973,Z1353,Z1353⟩,⟨(R Z2054 u39 39),(R (R Z6174 u16 16) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2846,Z7272,Z2846,Z2846⟩⟩,⟨⟨Z557,Z4200,Z557,Z557⟩,⟨(R u93 Z1486 93),Z5133,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6440 u58 58),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R Z7709 u58 58),(R u1 Z99 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4739,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1822,(R Z5404 u84 84),Z1822,Z1822⟩,⟨(R Z2486 u80 80),Z6807,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z284,Z3793,(R Z7824 u58 58),Z284⟩,⟨(R u88 Z1181 88),Z4863,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1950 u46 46),Z5674,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6963,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,⟨Z1381,Z5017,Z1381,Z1381⟩,⟨Z2071,(R (R Z6296 u16 16) u80 80),Z2071,Z2071⟩,⟨Z2878,(R (R Z7305 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z580,(R (R Z4256 u84 84) u86 86),Z580,Z580⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5199 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u60 Z2262 60),Z6546,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,(R (R Z7470 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7740 u64 64),Z139⟩,⟨(R Z985 u84 84),Z4764,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1838,(R Z5448 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z6848,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z317,Z3858,Z317,Z317⟩,⟨(R u29 Z1255 29),Z4915,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z5970 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u62 Z2743 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z502,Z4104,Z502,Z502⟩,⟨Z1408,(R (R Z5073 u84 84) u86 86),Z1408,Z1408⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6329 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u113 Z2934 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z607,(R Z4348 u86 86),Z607,Z607⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2314 109),(R Z6626 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z7496,(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4374,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5243,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z158,Z3641,Z7746,Z158⟩,⟨Z993,Z4772,Z993,Z993⟩,⟨Z1846,(R Z5469 u86 86),Z1846,Z1846⟩,⟨(R u49 Z2523 49),Z6856,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨Z1278,Z4923,Z1278,Z1278⟩,⟨(R u103 Z2008 103),Z5980,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2752 62),Z7082,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z510 u106 106),Z4123,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1413,(R Z5079 u84 84),Z1413,Z1413⟩,⟨Z2197,(R (R (R Z6340 u16 16) u58 58) u80 80),Z2197,Z2197⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7409 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7546,Z35⟩,⟨(R Z720 u80 80),Z4567,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1750,(R (R Z5314 u84 84) u86 86),Z1750,Z1750⟩,⟨(R u45 Z2386 45),Z6742,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3690,Z7776,(R Z190 u84 84)⟩,⟨(R u93 Z1082 93),(R Z4800 u86 86),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,Z5528,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6888,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3974,Z354,Z354⟩,⟨Z1335,(R Z4953 u86 86),Z1335,Z1335⟩,⟨Z2042,Z6050,Z2042,Z2042⟩,⟨(R u63 Z2805 63),Z7209,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z543,Z4171,Z543,Z543⟩,⟨(R u29 Z1468 29),Z5110,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z6384,Z2231,Z2231⟩,⟨(R u60 Z3061 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,Z7607,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4676,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1797 103),(R Z5357 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2466,(R (R Z6788 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z261,Z3758,(R Z7805 u58 58),Z261⟩,⟨Z1167,Z4829,Z1167,Z1167⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4015,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1358,Z4985,Z1358,Z1358⟩,⟨(R u103 Z2060 103),Z6210,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7291 u58 58) u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z562,Z4216,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5153,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,Z6504,Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R Z7715 u58 58),(R u1 Z104 1)⟩,⟨Z936,Z4747,Z936,Z936⟩,⟨Z1827,(R Z5425 u86 86),Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z6832,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3816,(R Z7836 u64 64),Z295⟩,⟨Z1187,Z4889,Z1187,Z1187⟩,⟨Z1957,Z5698,Z1957,Z1957⟩,⟨Z2681,Z7010,Z2681,Z2681⟩⟩,⟨⟨(R u42 Z475 42),(R Z4062 u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1388,Z5043,Z1388,Z1388⟩,⟨Z2076,(R (R Z6308 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2883,Z7348,Z2883,Z2883⟩⟩,⟨⟨(R Z588 u16 16),(R Z4278 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,(R Z5209 u86 86),Z1553,Z1553⟩,⟨(R (R Z2289 u106 106) u124 124),Z6570,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3335,(R (R (R Z7476 u16 16) u58 58) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,Z7516,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4402,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5254,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u109 Z2323 109),(R Z6672 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z163,Z3647,(R Z7751 u58 58),Z163⟩,⟨Z1003,Z4779,Z1003,Z1003⟩,⟨Z1850,(R Z5494 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6862 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u93 Z1292 93),Z4931,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),Z5996,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2763,Z7101,Z2763,Z2763⟩⟩,⟨⟨Z516,(R Z4132 u86 86),Z516,Z516⟩,⟨Z1421,(R Z5088 u86 86),Z1421,Z1421⟩,⟨Z2210,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2210,Z2210⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7415 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7552,(R u1 Z39 1)⟩,⟨(R Z745 u16 16),Z4572,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1759 u106 106),(R (R Z5323 u84 84) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2409 109),Z6758,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3710,Z7782,Z194⟩,⟨Z1113,(R Z4807 u86 86),Z1113,Z1113⟩,⟨Z1866,Z5547,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6918,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3980,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1343,(R Z4960 u86 86),Z1343,Z1343⟩,⟨Z2046,(R (R Z6110 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u103 Z2823 103),Z7251,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z547,Z4176,Z547,Z547⟩,⟨(R u29 Z1473 29),Z5118,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,(R Z6400 u64 64),Z2237,Z2237⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z7444 u16 16) u80 80),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),(R Z5376 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2473,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z265,Z3762,(R Z7811 u64 64),Z265⟩,⟨(R Z1172 u24 24),Z4839,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u60 Z2637 60),Z6950,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z4993,Z1368,Z1368⟩,⟨(R u103 Z2064 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u88 Z2870 88),(R (R Z7296 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z567,Z4231,Z567,Z567⟩,⟨(R u93 Z1495 93),Z5178,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u42 Z2255 42),Z6518,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u96 Z3310 96),(R (R Z7463 u16 16) u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7724 u58 58),(R u65 Z118 65)⟩,⟨Z957,Z4754,Z957,Z957⟩,⟨Z1831,(R Z5433 u86 86),Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z6839,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3824,(R Z7842 u64 64),(R Z299 u86 86)⟩,⟨Z1200,(R Z4905 u84 84),Z1200,Z1200⟩,⟨Z1966,Z5774,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z7028 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u42 Z479 42),Z4083,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2887,(R Z7387 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z594,(R Z4314 u86 86),Z594,Z594⟩,⟨(R u29 Z1567 29),(R Z5216 u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6592 u58 58),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3351,(R (R Z7481 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7522,(R u65 Z26 65)⟩,⟨Z671,Z4492,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5273,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2328 109),(R Z6704 u58 58),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z167,Z3656,Z7757,Z167⟩,⟨(R Z1010 u24 24),(R Z4786 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1854,Z5512,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3879,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1309,(R Z4939 u84 84),Z1309,Z1309⟩,⟨(R u103 Z2024 103),Z6008,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2783 u86 86),(R (R Z7191 u16 16) u80 80),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z530,Z4142,Z530,Z530⟩,⟨(R u60 Z1428 60),(R Z5093 u86 86),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R u63 Z3016 63),(R (R Z7421 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7566 u64 64),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4599,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u106 106),(R Z5340 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 Z2421 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z7794 u58 58),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),Z4814,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1870,Z5572,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3990 u86 86),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1349,Z4967,Z1349,Z1349⟩,⟨Z2050,Z6126,Z2050,Z2050⟩,⟨Z2840,(R Z7262 u58 58),Z2840,Z2840⟩⟩,⟨⟨Z554,(R Z4195 u86 86),Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),Z5128,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7448 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7691,(R u1 Z90 1)⟩,⟨Z896,(R Z4736 u86 86),Z896,Z896⟩,⟨Z1819,(R Z5385 u84 84),Z1819,Z1819⟩,⟨(R Z2483 u80 80),Z6800,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z275,Z3767,(R Z7820 u58 58),Z275⟩,⟨(R u88 Z1178 88),Z4845,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1946 u46 46),Z5666,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u60 Z2648 60),Z6955,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4035,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5012,Z1375,Z1375⟩,⟨Z2068,Z6286,Z2068,Z2068⟩,⟨(R u88 Z2875 88),(R (R Z7302 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z574,Z4239,Z574,Z574⟩,⟨(R u29 Z1506 29),(R Z5194 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2259 60),Z6536,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7734,(R u65 Z128 65)⟩,⟨Z979,Z4759,Z979,Z979⟩,⟨Z1835,(R Z5439 u86 86),Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z6843,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z306,Z3830,Z306,Z306⟩,⟨(R u96 (R u88 Z1247 88) 96),Z4909,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z1971,Z5803,Z1971,Z1971⟩,⟨(R u113 Z2726 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨(R Z2133 u106 106),(R (R Z6324 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z601,(R Z4332 u86 86),Z601,Z601⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5225,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2306 45),Z6612,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R (R (R Z7486 u16 16) u58 58) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,Z7533,(R u65 Z30 65)⟩,⟨Z714,Z4553,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5298,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6725,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z182,Z3674,Z7769,Z182⟩,⟨Z1042,(R Z4793 u84 84),Z1042,Z1042⟩,⟨Z1858,Z5522,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3883,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1328,(R Z4946 u84 84),Z1328,Z1328⟩,⟨(R u103 Z2028 103),Z6024,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,(R (R Z7200 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z538,Z4154,Z538,Z538⟩,⟨Z1442,Z5102,Z1442,Z1442⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7436 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R Z7585 u58 58),(R u65 Z63 65)⟩,⟨Z776,Z4606,Z776,Z776⟩,⟨(R Z1788 u39 39),(R Z5347 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6784 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z244,Z3735,Z7801,Z244⟩,⟨Z1148,Z4821,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5593,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1354,Z4974,Z1354,Z1354⟩,⟨(R Z2055 u39 39),(R (R Z6176 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,(R Z7275 u58 58),Z2852,Z2852⟩⟩,⟨⟨Z558,Z4203,Z558,Z558⟩,⟨(R u93 Z1487 93),Z5134,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u42 Z2246 42),(R Z6446 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,Z7710,(R u1 Z100 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4741,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1823,(R Z5408 u84 84),Z1823,Z1823⟩,⟨(R Z2487 u80 80),Z6811,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z286,Z3794,(R Z7830 u58 58),Z286⟩,⟨(R u88 Z1182 88),Z4864,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,Z5675,Z1951,Z1951⟩,⟨(R Z2677 u84 84),Z6985,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨Z1382,Z5023,Z1382,Z1382⟩,⟨Z2072,(R (R Z6297 u16 16) u80 80),Z2072,Z2072⟩,⟨(R u88 Z2879 88),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z581,(R Z4258 u84 84),Z581,Z581⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5202 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2273,Z6548,Z2273,Z2273⟩,⟨Z3325,(R (R (R Z7471 u16 16) u58 58) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7741,Z141⟩,⟨(R Z986 u84 84),(R Z4768 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1839,(R Z5449 u86 86),Z1839,Z1839⟩,⟨(R u113 Z2517 113),Z6849,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3859,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1260 29),Z4916,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,(R (R Z5972 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2744,(R (R Z7074 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z506,Z4105,Z506,Z506⟩,⟨Z1409,(R Z5074 u84 84),Z1409,Z1409⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6330 u16 16) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u113 Z2939 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z611,(R Z4352 u86 86),Z611,Z611⟩,⟨(R u93 Z1593 93),Z5231,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36119 ok36119)
