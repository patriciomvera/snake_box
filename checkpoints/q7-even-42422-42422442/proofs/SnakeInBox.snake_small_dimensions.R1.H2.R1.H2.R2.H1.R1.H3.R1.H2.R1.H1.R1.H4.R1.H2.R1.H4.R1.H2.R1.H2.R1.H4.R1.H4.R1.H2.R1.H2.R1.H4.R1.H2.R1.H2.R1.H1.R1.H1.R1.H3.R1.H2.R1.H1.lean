import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 1153003977508569102) (lf 57349)) (node (lf 99517413499013) (lf 1116992774085738550) (lf 7674737355146901635140) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 7896017203845363302440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 9150666034429723279432) (lf 16577847527) (lf 16577847527))) (node (node (lf 13355901063) (lf 3195211) (lf 8707908119275567382548) (lf 13355901063)) (node (lf 15772016811) (lf 1135023667417153620) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159878) (lf 100067101294636) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091627) (lf 10403086356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3473789) (lf 107763145932836) (lf 9731956871)) (node (lf 93089501971846011145191444) (lf 8855256889685120040976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 9298059828740921819182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867093) (lf 1130517868833275972) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 107213658521640) (lf 1153051258119880742) (lf 10671546503)) (node (lf 2056347) (lf 7379517371482252951582) (lf 2056347) (lf 2056347)) (node (lf 15101321425) (lf 109963377180726) (lf 15101321425) (lf 15101321425)) (node (lf 1153060609606779068) (lf 936823494652919816) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597575) (lf 3457321) (lf 129751902421006) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 123156241842240) (lf 8781587036667273412678) (lf 88859811120685952352403462)) (node (lf 5436416071) (lf 963862685005905960) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205487591464) (lf 138555109113976) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13490004103) (lf 3539291) (lf 7305658333195195957270) (lf 13490004103)) (node (lf 130304812884133) (lf 7379409277394614468624) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948553) (lf 7822320301741961707564) (lf 16174948553) (lf 16174948553)) (node (lf 62129856897071) (lf 1130538756467507222) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1225023080250851336) (lf 774708755769425936) (lf 7305793448880598712356) (lf 1225023080250851336)) (node (lf 93694038668630720082395158) (lf 116557896908816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272724) (lf 9298239972726016966702) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7986896951) (lf 140754334302278) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220745) (lf 11544059948) (lf 17181474884) (lf 1220745)) (node (lf 1564735) (lf 7822320294045380313118) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8855401025763917086774) (lf 1925349) (lf 1925349)) (node (lf 141303889133792) (lf 9076734907762302648328) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 6125057704176870785044) (lf 4630814725)) (node (lf 57727112241189) (lf 1080973869248479267) (lf 1153051260938453072) (lf 57727112241189)) (node (lf 110514274869385) (lf 138549740404776) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 9298276037806919712880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3228009) (lf 1044917583901818902) (lf 11476770955)) (node (lf 131403384971431) (lf 6641602564839673528336) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 9150548925446248644652) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1130538757541249062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 774708756708950046) (lf 11140530214) (lf 14161207443)) (node (lf 31339772813353) (lf 6420223629252828135454) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 109963242962996) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 8707529810309797806088) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777367054) (lf 963865983540641827) (lf 15570206824) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 9150548917749667250206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 16107044928) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 738667308461096972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 127553281785876) (lf 4764803079)) (node (lf 92919873962120) (lf 15033983072) (lf 92919873962120) (lf 92919873962120)) (node (lf 1663115) (lf 95669054717996) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 137997837041672) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 3482023) (lf 9076734915458884042774) (lf 774698310208405636)) (node (lf 12282405043) (lf 9297942718657935556624) (lf 12282405043) (lf 12282405043)) (node (lf 120960574849172) (lf 8855256906177794457646) (lf 120960574849172) (lf 120960574849172)) (node (lf 1153054011731837160) (lf 2056308) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 954862087049461892) (lf 1080953531370700830) (lf 7305793449980110340134) (lf 954862087049461892)) (node (lf 417835) (lf 6715398556030482104350) (lf 417835) (lf 417835)) (node (lf 138553499295956) (lf 9298113875234985246772) (lf 138553499295956) (lf 138553499295956)) (node (lf 17181909238) (lf 7674593206973476683784) (lf 17181909238) (lf 17181909238))) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1062958370958917688) (lf 1466531)) (node (lf 11953940559313576148996) (lf 8855211866882985787432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070777794724) (lf 1135043453861691456) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457297) (lf 140746884055052) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 7231862345302922264590) (lf 548871)) (node (lf 6641602578041397330052) (lf 109955995140131) (lf 1153030369411907652) (lf 6641602578041397330052)) (node (lf 13490512007) (lf 9297969753449839362088) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 131955623329876) (lf 16577781927) (lf 16577781927))) (node (node (lf 22541129293831) (lf 3178833) (lf 6125057705276382412822) (lf 22541129293831)) (node (lf 24741897609229) (lf 1117010368419266646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065127054) (lf 8855256905078282829868) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823917) (lf 1130511268542185492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3383707) (lf 129753378816036) (lf 11745222795)) (node (lf 846776247694688404) (lf 9664200720) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272597) (lf 131953073193006) (lf 6510272597) (lf 6510272597)) (node (lf 68727329169461) (lf 1130534361507938372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 13087604776) (lf 13959299128) (lf 14429642887)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 9150485880549023481910) (lf 17248821469) (lf 17248821469)) (node (lf 210014640652350) (lf 7305793433487435923464) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597587) (lf 3391789) (lf 140747018272782) (lf 1597587)) (node (lf 100616656707719) (lf 136350381572160) (lf 1044943972986585158) (lf 100616656707719)) (node (lf 5436416069) (lf 109962437656616) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 8855446078252865290324) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342520453) (lf 3490145) (lf 1153012774138593302) (lf 11342520453)) (node (lf 1062952877763674276) (lf 9150296708473952649232) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948497) (lf 9298059827641410191404) (lf 16174948497) (lf 16174948497)) (node (lf 13503521126143666995246) (lf 137999716089892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956873) (lf 900809545336029200) (lf 1153029267752779812) (lf 9731956873)) (node (lf 100617327796375) (lf 136349106503696) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 7896026217641687826484) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 138004279492712) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269899) (lf 1116987276527599660) (lf 130855172161606) (lf 1269899)) (node (lf 532543) (lf 117658348077086) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 9298167919530025418806) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1153049057083326472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3309881) (lf 7305649324896429572116) (lf 13221568645)) (node (lf 31338833158153) (lf 1135017068199903304) (lf 8781713156148537688168) (lf 31338833158153)) (node (lf 128107132035269) (lf 9150539916047970631720) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 10402988040) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 140747555143702) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 9298167914032467279916) (lf 6241820693) (lf 6241820693)) (node (lf 1657386792527921232) (lf 16845930564) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5704425491) (lf 819744752982736926) (lf 127554489745446) (lf 5704425491)) (node (lf 66524279136297) (lf 92369580261406) (lf 66524279136297) (lf 66524279136297)) (node (lf 1663131) (lf 8855337974269622157364) (lf 1663131) (lf 1663131)) (node (lf 66528440393785) (lf 8707538817509052563464) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302673) (lf 1116988373152940067) (lf 135255768875116) (lf 1302673)) (node (lf 175926223011896) (lf 9298167906335885885470) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 1008922871206674496) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1153011673955860492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 891794094777892884) (lf 2617434119)) (node (lf 127554691580040) (lf 16644333688) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966988999) (lf 8855220876281263800364) (lf 14966988999) (lf 14966988999)) (node (lf 1941613) (lf 10403020812) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3277173) (lf 9076843001849941131286) (lf 1171471)) (node (lf 16308953267) (lf 98965710602256) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 11677466670) (lf 7986667591) (lf 7986667591)) (node (lf 1153054011597586640) (lf 2097403) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 30238650327047) (lf 1134996726899245086) (lf 7674737338654227218470) (lf 30238650327047)) (node (lf 1548459) (lf 7822203200455068467230) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 8855446060660679245876) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 1153012773199069192) (lf 2072827) (lf 2072827))) (node (node (lf 29139809902597) (lf 100066497396790) (lf 1044949469739221048) (lf 29139809902597)) (node (lf 117111478853765) (lf 6715398561528040243240) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 131954818023496) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1153029266142167052) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1153011674090078222) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1335360) (lf 1153035866970128452) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 7822239234749645635624) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642313) (lf 131955757547606) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9740061023700435124228) (lf 3178841) (lf 7305649325995941199894) (lf 9740061023700435124228)) (node (lf 11068532865973856059428) (lf 1135030262339436640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750363153) (lf 11543248940) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 10403102742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6420178585566483398790) (lf 3506559) (lf 17181212708) (lf 6420178585566483398790)) (node (lf 846776247694688404) (lf 1134986279256588304) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967255) (lf 8265096203806836424750) (lf 8120967255) (lf 8120967255)) (node (lf 112434528969722038816768052) (lf 140754334285892) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118209782145171) (lf 1008898686447255592) (lf 950328) (lf 118209782145171)) (node (lf 499765) (lf 10603724830) (lf 499765) (lf 499765)) (node (lf 876645) (lf 123157516910646) (lf 876645) (lf 876645)) (node (lf 141304224751857) (lf 1153029265873731592) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1153056754067488782) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 13423108168) (lf 140750776860742) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 8855337967672552390696) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803301) (lf 9298239993616737894484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110512261177481) (lf 3195235) (lf 114359276273686) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 6715371526736136437776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 131952938975276) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 137999849816102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 13087408144) (lf 1153030367264423972) (lf 14026940557)) (node (lf 135801968320663) (lf 8855391997673941401616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 900818886352961588) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 17181925492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156136825651212) (lf 810743601377476654) (lf 127557308317776) (lf 156136825651212)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 963880277192015936) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1153056753664835592) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7305658332095684329492) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 14227767363) (lf 140753326997612) (lf 10920724715757726105608)) (node (lf 1044949476249747652) (lf 9150548923247225389096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 1130511267736879112) (lf 1925227) (lf 1925227))) (node (node (lf 1140957189) (lf 3342701) (lf 1153029266813255702) (lf 1140957189)) (node (lf 1071961176664260750) (lf 6715398548333900709904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 8264952088618760306734) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 16846028880) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645083369476) (lf 900827138461597726) (lf 17181229094) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 9150341752166807830558) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 117659824472116) (lf 8389402717) (lf 8389402717)) (node (lf 8121131113) (lf 7231862342004387381256) (lf 8121131113) (lf 8121131113))) (node (node (lf 1335331) (lf 98966985769012) (lf 2097268) (lf 1335331)) (node (lf 680003) (lf 6641602578033813061672) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1008923970718318656) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 107761535320076) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 140747420925972) (lf 9597689991)) (node (lf 3020251147) (lf 963886879429279828) (lf 3020251147) (lf 3020251147)) (node (lf 14966988943) (lf 98967589650476) (lf 14966988943) (lf 14966988943)) (node (lf 62129722662957) (lf 137998105477132) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 25840603750411) (lf 3424633) (lf 7231871364596804927524) (lf 25840603750411)) (node (lf 31339638579237) (lf 9150395787665754980368) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1116988373153087534) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 138001997414456) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777031044682629126) (lf 783718705078321192) (lf 8707800042780114944038) (lf 10256777031044682629126)) (node (lf 1564843) (lf 9150368773764572102686) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 900819985864589366) (lf 15101321431) (lf 15101321431)) (node (lf 68727329366109) (lf 114358336749576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 140751447654456) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 7822203205952626606120) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 8265096218100487585864) (lf 7449927719) (lf 7449927719)) (node (lf 3293463) (lf 936825696092291084) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 107761669537806) (lf 1597573)) (node (lf 56628003266567) (lf 116559171977280) (lf 140750642643012) (lf 56628003266567)) (node (lf 44535120453701) (lf 9297978760649094119464) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487820872) (lf 136354475212896) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9740205152083120300038) (lf 3342681) (lf 9076536757075279380502) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 6198817656675055681552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791027728) (lf 1080958476085624876) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1135039063399366828) (lf 1130511268676403222) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 44531361898505) (lf 734173610343907344) (lf 1062939679261130788) (lf 44531361898505)) (node (lf 65424767508519) (lf 8265042144118633463824) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120868937) (lf 8265105211006091182126) (lf 8120868937) (lf 8120868937)) (node (lf 8121147495) (lf 1130531063107223622) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 819749701120606252) (lf 114362363281476) (lf 7896026205551422750854)) (node (lf 1024061) (lf 1080950779504230430) (lf 1024061) (lf 1024061)) (node (lf 942183) (lf 8265096208204882935862) (lf 942183) (lf 942183)) (node (lf 1157563659344281824) (lf 8560226073697495678984) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 675621311724306452) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 963880277192015907) (lf 1044949470544724048) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 117659019165736) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 9150666042126304673878) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 3342691) (lf 135249997512726) (lf 1006739467)) (node (lf 11142112669538808283150) (lf 7822176171160722800656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430150867) (lf 8855392013067104190508) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 1130512369261789222) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3422724115) (lf 1116982327450206224) (lf 1153049058962374692) (lf 3422724115)) (node (lf 1107986125593821334) (lf 9150593946049359642640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827027) (lf 1008905279020466228) (lf 1827027) (lf 1827027)) (node (lf 1117028513516142774) (lf 7674476113383164837896) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 52228882882575) (lf 900815593925050414) (lf 135253889826896) (lf 52228882882575)) (node (lf 12819292319) (lf 9150539910550412492830) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1135017065582231616) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3375425) (lf 9932570644) (lf 1105927)) (node (lf 92919941079177) (lf 14362001475) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 9298167911833444024360) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960523) (lf 1044920334828765192) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743115) (lf 3342703) (lf 8781541974282720559126) (lf 95117487743115)) (node (lf 3691421747) (lf 7822203192758487072784) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 100067235512366) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 16846258284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147925125) (lf 954852741804097566) (lf 1044926379994841126) (lf 12147925125)) (node (lf 516157) (lf 7822194193255813709854) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 138550545711156) (lf 1024093) (lf 1024093)) (node (lf 13872496543863466164280) (lf 91268592222216) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 417827) (lf 954862087988478004) (lf 1044942872669356088) (lf 417827)) (node (lf 1728707) (lf 94569274638376) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1080987063388209216) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 130851279847436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 1153030366190682132) (lf 10134610055)) (node (lf 11745468587) (lf 1117009266760155220) (lf 11745468587) (lf 11745468587)) (node (lf 16040845511) (lf 9150395803058917769260) (lf 16040845511) (lf 16040845511)) (node (lf 13429734148749317144620) (lf 85221681070094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 747687705881919524) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 100065222246416) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 7896107279136445759534) (lf 135804653068487) (lf 135804653068487)) (node (lf 16309182643) (lf 138005219033144) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279781031942) (lf 819747502097350696) (lf 8707908129171172032550) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 1008906378532094006) (lf 1826975) (lf 1826975)) (node (lf 141304224653533) (lf 9127755784) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95119098552453) (lf 1008906383028650038) (lf 140753326932024) (lf 95119098552453)) (node (lf 1630279) (lf 810740296198815784) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8855401035659521736776) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 81373390077966) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 6125057700878335901710) (lf 155653)) (node (lf 125906229502117) (lf 1116999922186387510) (lf 8560181070686570725444) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8264952085320225423400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 9298276015816687157320) (lf 16040911047) (lf 16040911047))) (node (node (lf 13356032135) (lf 3244363) (lf 1044916485195890708) (lf 13356032135)) (node (lf 15771984011) (lf 1008923977362178134) (lf 15771984011) (lf 15771984011)) (node (lf 999913480043151502) (lf 7822239236948668891180) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057873069) (lf 16845537300) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671497359) (lf 3506557) (lf 108862657576996) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 9150404794865009737744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 116559910174766) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727597867061) (lf 1044942876092203076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 900812295390167080) (lf 140748629377062) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 7896107283534492270646) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513899808129212) (lf 1062924286098341896) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3162411) (lf 130851414065166) (lf 1204363)) (node (lf 100617059377319) (lf 123151745310784) (lf 9076734941847163109446) (lf 100617059377319)) (node (lf 7047028807) (lf 1008898681950699560) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 8855401042256591503444) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731907717) (lf 3318163) (lf 7674593214670058078230) (lf 9731907717)) (node (lf 130303739076749) (lf 86871082516496) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 7896107278036934131756) (lf 14027399313) (lf 14027399313)) (node (lf 7584210991) (lf 11007123492) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023080250834952) (lf 810737552788455440) (lf 8560172045895129923620) (lf 1225023080250834952)) (node (lf 93696104730989123407855654) (lf 117657408552976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248285167688) (lf 819754092523339828) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 7986798679) (lf 1044949473161969744) (lf 7986798679) (lf 7986798679))) (node (node (lf 10067542152) (lf 13087637548) (lf 114362497499206) (lf 10067542152)) (node (lf 4362592311) (lf 8855337962174994251806) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 9150548930943806783542) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281824) (lf 1153035862943596552) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 90169885884436) (lf 9463472261)) (node (lf 31338833174537) (lf 1117002669690388552) (lf 1153052360450097232) (lf 31338833174537)) (node (lf 128107132035271) (lf 7896161319033439420456) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 1130485978969063432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 3260777) (lf 1062931982679736342) (lf 13624254603)) (node (lf 131403384971407) (lf 774698305040252944) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 9298122878036193493036) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 1269816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 783713199668355102) (lf 107763280150566) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 6641584558137745408030) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 7822320306140008218676) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 1153002877594271752) (lf 2039929) (lf 2039929))) (node (node (lf 10671546511) (lf 1008901984982138926) (lf 135255500439656) (lf 10671546511)) (node (lf 1441187619047702584) (lf 9298122870339612098590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 16643981376) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 7231862344203410636812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 129752305074196) (lf 1543626759)) (node (lf 127554691580068) (lf 16107044899) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772246155) (lf 7822203208151649861676) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130538755527983112) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567664820362) (lf 3178869) (lf 1153035863883120662) (lf 94567664820362)) (node (lf 12148170899) (lf 6715425569931664982032) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9150404811357684154414) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 16510050422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 1116979577059827742) (lf 7674728331454972461094) (lf 1237015)) (node (lf 1414164371881738282) (lf 783713200876404766) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826911) (lf 8265105214304626065460) (lf 1826911) (lf 1826911)) (node (lf 16712122600) (lf 8560036922513145774088) (lf 16712122600) (lf 16712122600))) (node (node (lf 1351717) (lf 1116991674574110772) (lf 108859436351544) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 9150359772062875484200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 116561655005256) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 7305649321597894688782) (lf 155659)) (node (lf 8412526040113757855906) (lf 109962102112320) (lf 8560226106682844512324) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 819747495453573160) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 136353669906516) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133315338247) (lf 3211601) (lf 90170020102166) (lf 40133315338247)) (node (lf 59926403964941) (lf 1135024764781297750) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770662473870) (lf 9150404810258172526636) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091565) (lf 1130531059751780372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 3408255) (lf 130852890460196) (lf 10671480967)) (node (lf 103366241173668) (lf 954842291477413904) (lf 103366241173668) (lf 103366241173668)) (node (lf 5839167561) (lf 136351119769646) (lf 5839167561) (lf 5839167561)) (node (lf 112434676557187077582389332) (lf 138001863573572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 954855490918711336) (lf 15570108472) (lf 14429905047)) (node (lf 532541) (lf 8855256897381701435422) (lf 532541) (lf 532541)) (node (lf 17248821457) (lf 9298059833138968330294) (lf 17248821457) (lf 17248821457)) (node (lf 210014640521278) (lf 7674728314962298044424) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 1153029266276384782) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 138549404860480) (lf 9076843028238220197958) (lf 127005875314855)) (node (lf 57729796874309) (lf 7822320299542938452008) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 9150593983432754987092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 3514795) (lf 10066788374) (lf 13490004101)) (node (lf 1062944631225090188) (lf 9297870661063897497616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353737) (lf 116559775957036) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194347) (lf 11141341222) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059465) (lf 900799095143686160) (lf 8560181053094384680996) (lf 114908697059465)) (node (lf 135801968418983) (lf 138548129792016) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 8264961099116549947444) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 140753058881640) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 156134677839884) (lf 1116999921515298860) (lf 13288505414) (lf 156134677839884)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 9150666024534118629430) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 1062924286635638792) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3326265) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 57728185999397) (lf 1135017070347386952) (lf 1062977063193772136) (lf 57728185999397)) (node (lf 114912455598217) (lf 9298113868637915480104) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 16845438984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3244397) (lf 7305793441184017317910) (lf 1155085)) (node (lf 855780147877691534) (lf 8855211853688846254096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 9150666019036560490540) (lf 7852433477) (lf 7852433477)) (node (lf 132507192107241) (lf 13288824902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3556941829) (lf 878301993499017246) (lf 129753513033766) (lf 3556941829)) (node (lf 35737953542185) (lf 7895963155152276619294) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 9150485879449511854132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147497) (lf 1153003977105915912) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843359) (lf 1116988376039227438) (lf 17181802604) (lf 1843359)) (node (lf 565315) (lf 9150666011339979096094) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1080980466318344256) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 91268860657676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 936830091722686484) (lf 4764917767)) (node (lf 127554691563656) (lf 16912769148) (lf 127554691563656) (lf 127554691563656)) (node (lf 16040730823) (lf 9297942734051098345516) (lf 16040730823) (lf 16040730823)) (node (lf 68727060930667) (lf 16845471756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 17043571204107) (lf 3309941) (lf 140747555635222) (lf 17043571204107)) (node (lf 16308920467) (lf 7822230214356251344912) (lf 16308920467) (lf 16308920467)) (node (lf 5839052823) (lf 954858784151830574) (lf 5839052823) (lf 5839052823)) (node (lf 1990771) (lf 107762541953080) (lf 1990771) (lf 1990771))) (node (node (lf 47830836371463) (lf 1135014319085289502) (lf 8560181054193896308774) (lf 47830836371463)) (node (lf 1548443) (lf 7895990176750040891422) (lf 1548443) (lf 1548443)) (node (lf 778327) (lf 9150593965840568942644) (lf 778327) (lf 778327)) (node (lf 2056435) (lf 9127264264) (lf 2056435) (lf 2056435))) (node (node (lf 55528894308389) (lf 900819991971561526) (lf 1062963868517138488) (lf 55528894308389)) (node (lf 125907571875973) (lf 783718698434543656) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 136352864600136) (lf 7047274535) (lf 7047274535)) (node (lf 3162391) (lf 7674737324360576057356) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 91268994875406) (lf 1138821)) (node (lf 1368103) (lf 548928) (lf 1044942873474957380) (lf 1368103)) (node (lf 15503777927) (lf 8264961092519480180776) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 136353804124246) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740205138888510980100) (lf 3211609) (lf 8560027923010472411158) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 1135030264486920288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843385361) (lf 954857684640202796) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218402152620) (lf 16845553686) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187857) (lf 3539327) (lf 882795691481956388) (lf 1187857)) (node (lf 103366241058964) (lf 109960827043856) (lf 103366241058964) (lf 103366241058964)) (node (lf 8120885321) (lf 8855392014166615818286) (lf 8120885321) (lf 8120885321)) (node (lf 112434676557187076642734132) (lf 936857584546742342) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 100615985488007) (lf 1116999921246863400) (lf 16509747256) (lf 100615985488007)) (node (lf 8389107765) (lf 954849988058808350) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 131953610063926) (lf 942181) (lf 942181)) (node (lf 141304224751841) (lf 7674737322161552801800) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 6051207677487115059220) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 1153056757825585222) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 9150485872852442087464) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 9298276022413756923988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490266249) (lf 3228003) (lf 127553416003606) (lf 13490266249)) (node (lf 1433647) (lf 756683906530738192) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 136350985551916) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 882796796832153638) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940553) (lf 954852740864573456) (lf 8707908128071660404772) (lf 14026940553)) (node (lf 855784546461073558) (lf 9150539902853831098384) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 12080119860) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 140754334695542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1279072875734794252) (lf 95668450885678) (lf 129756331606096) (lf 1279072875734794252)) (node (lf 516143) (lf 7896161313535881281566) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1008916274136809536) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 78074720927756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7674593213570546450452) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 14228676692) (lf 1153056760509939822) (lf 10920940896786378440740)) (node (lf 936859236700815496) (lf 9298122875837170237480) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 891797947497889800) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 3211631) (lf 7674737329858134196246) (lf 3020038157)) (node (lf 1071961176664227982) (lf 783705504295010320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 9297969756748374245422) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074449) (lf 15570526312) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147925139) (lf 10940039198) (lf 882796790993584166) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 9297915704756752678942) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 794717) (lf 123157382692916) (lf 794717) (lf 794717)) (node (lf 66528306077753) (lf 8707601867903835865096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 900818892459933748) (lf 17181884534) (lf 303139)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304034852) (lf 1080981565829988416) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244301) (lf 108861046964236) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 7674728321559367811092) (lf 10134560903)) (node (lf 7181017131) (lf 963886881576763476) (lf 7181017131) (lf 7181017131)) (node (lf 16040730767) (lf 7822230229749414133804) (lf 16040730767) (lf 16040730767)) (node (lf 68727060930605) (lf 747682759824424974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603750407) (lf 3449251) (lf 7305658340891777351716) (lf 25840603750407)) (node (lf 31339638579221) (lf 9297969740255699828752) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038389123694614) (lf 1135002771931004974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7718199347) (lf 114359611818040) (lf 7718199347) (lf 7718199347))) (node (node (lf 10256777044239291965458) (lf 810740295393411107) (lf 936839989743452198) (lf 10256777044239291965458)) (node (lf 1564827) (lf 810734798640676894) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 12214337590) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 127552476479496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274414891845003001860) (lf 963870386754863158) (lf 127551134302264) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 7895990182247599030312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 8855392028460266979400) (lf 7986798663) (lf 7986798663)) (node (lf 3326231) (lf 8707908114877520871436) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 108861181181966) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 117653516058659) (lf 1153056757691367492) (lf 88859811120685952419553314)) (node (lf 4899528773) (lf 900812289283194920) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487820840) (lf 138553498501216) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152083120300036) (lf 3359067) (lf 1153011674626949142) (lf 9740205152083120300036)) (node (lf 130303739125925) (lf 6420178585559972954128) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271052884049936) (lf 1116987273641459756) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1957999) (lf 1130512368188047382) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 756694357259911184) (lf 90167738564644) (lf 44531361882121)) (node (lf 65424767508503) (lf 8855337954478412857360) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967241) (lf 8855446057362144362542) (lf 8120967241) (lf 8120967241)) (node (lf 8121147479) (lf 138001997791302) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237141) (lf 94562295316515) (lf 127556503011396) (lf 1237141)) (node (lf 12685058221) (lf 1116979577060065310) (lf 12685058221) (lf 12685058221)) (node (lf 942187) (lf 8855392018564662329398) (lf 942187) (lf 942187)) (node (lf 141304157634800) (lf 8707800026287440527368) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7231799298206673846292) (lf 4630618117)) (node (lf 1384489) (lf 963880282359513160) (lf 9076843033735778336848) (lf 1384489)) (node (lf 7047028745) (lf 123156577386536) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 9150666047623862812768) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 3539301) (lf 17181098006) (lf 2885787659)) (node (lf 11142328842320922066958) (lf 8855193839290336739344) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309199059) (lf 9150539918246993887276) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1130533259983028262) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 1134986279256350736) (lf 1153051257985663012) (lf 3422740499)) (node (lf 1107989974220062870) (lf 9298167898639304491024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827019) (lf 1080962874132135988) (lf 1827019) (lf 1827019)) (node (lf 1117028513516011702) (lf 1152998479547695112) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1288063580368977934) (lf 11677319203) (lf 17181573200) (lf 1288063580368977934)) (node (lf 12819226783) (lf 9298113863140357341214) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 14227767360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 82472767504396) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 107762072190996) (lf 1006706695)) (node (lf 128104447402149) (lf 15033172003) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 9298275998224501112872) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960491) (lf 1130531058946473992) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 3375473) (lf 9076689879462610255894) (lf 95117487743109)) (node (lf 3557187603) (lf 8264925050528321617936) (lf 3557187603) (lf 3557187603)) (node (lf 120960574963860) (lf 7822239238048180518958) (lf 120960574963860) (lf 120960574963860)) (node (lf 141303419347153) (lf 15973179502) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408773) (lf 954870333990141982) (lf 1062940778772758566) (lf 14295408773)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 8265096207105371308084) (lf 15101305045) (lf 15101305045)) (node (lf 141303956300009) (lf 747672308692598792) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 963869287243235380) (lf 140750642249784) (lf 1351843)) (node (lf 1613893) (lf 7822194198753371848744) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1117015860944044096) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 9396191244) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8560226080294565445652) (lf 11208351879)) (node (lf 11611234443) (lf 1117009268907638868) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 9297969755648862617644) (lf 14966907023) (lf 14966907023)) (node (lf 13429788193594314407980) (lf 1130512367651176462) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96216999387275) (lf 3391869) (lf 9076545771971115532324) (lf 96216999387275)) (node (lf 64325255864357) (lf 7822239221555506102288) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 8265042160611307880494) (lf 135804116066455) (lf 135804116066455)) (node (lf 1126035163082014898) (lf 891820488761327684) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10671546515) (lf 92363272028195) (lf 8781695105466144456742) (lf 10671546515)) (node (lf 2056371) (lf 8855247890182446678046) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1080963973643763766) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 17180983304) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692598437) (lf 1008913531129298998) (lf 140753461166136) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 7379508369780556333096) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 9150548940839411433544) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 6051207674188580175886) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 90169483231246) (lf 155655)) (node (lf 125905692565637) (lf 1135007172595253302) (lf 891820486144081988) (lf 125905692565637)) (node (lf 14430052551) (lf 8855247895680004816936) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 117661971955796) (lf 16040911015) (lf 16040911015))) (node (node (lf 7305658333200028598407) (lf 3293515) (lf 1153049057888632852) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 1080981571400237142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071971074081079438) (lf 7896026213243641315372) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104127639725) (lf 85222083723284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745239183) (lf 3539325) (lf 114360215797796) (lf 11745239183)) (node (lf 99517816152213) (lf 9297978747454954586128) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 117659421818926) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528305913909) (lf 1130531062973005892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708439) (lf 900827139132686376) (lf 13153894456) (lf 14429708439)) (node (lf 1548349) (lf 7822239229252087496734) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 8265042165009354391606) (lf 141302345474257) (lf 141302345474257)) (node (lf 1139548160517701820) (lf 74774575775752) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335435) (lf 3309867) (lf 135249460641806) (lf 1335435)) (node (lf 96218610196615) (lf 123158389325888) (lf 1153035867104346182) (lf 96218610196615)) (node (lf 4899528713) (lf 1116985074618204200) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 9150548947436481200212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92918464454789) (lf 3375457) (lf 8560036930209727168534) (lf 92918464454789)) (node (lf 130304812884109) (lf 7822131135164449013776) (lf 130304812884109) (lf 130304812884109)) (node (lf 16175079633) (lf 8855337969871575646252) (lf 16175079633) (lf 16175079633)) (node (lf 7449960495) (lf 16845668388) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 819744752043212816) (lf 8781532974780047196196) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 123154966773776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272712) (lf 7379517383576880857140) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 7986667575) (lf 1130538760359821392) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302683) (lf 954857684640038947) (lf 127556637229126) (lf 1302683)) (node (lf 4362592303) (lf 9298059819944828796958) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 738671706507608084) (lf 10000343173)) (node (lf 57728185999399) (lf 1117002671837872200) (lf 140751447949392) (lf 57728185999399)) (node (lf 114912455614601) (lf 8265096200508301541416) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 1130493675550572552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3309929) (lf 82471157170198) (lf 11476787339)) (node (lf 105015105872015) (lf 94567664025616) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 8855446056262632734764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 2056248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 810737553727979550) (lf 108862791794726) (lf 1220629)) (node (lf 35737953558569) (lf 6715371534432717832222) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 7896107282434980642868) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 6124994647185017716744) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12819095695) (lf 1008913530592428078) (lf 17181769832) (lf 12819095695)) (node (lf 175926223028284) (lf 8855446048566051340318) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 16912449600) (lf 7047258149) (lf 7047258149)) (node (lf 3490055) (lf 8560027917512914272268) (lf 3490055) (lf 3490055)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9933062164) (lf 2617368583)) (node (lf 1044928033423917192) (lf 16107462768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415751) (lf 7895990184446622285868) (lf 14027415751) (lf 14027415751)) (node (lf 16040943787) (lf 140747891343368) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 3195253) (lf 8707908120375079010326) (lf 94567463469188)) (node (lf 16308936883) (lf 810727102059282448) (lf 16308936883) (lf 16308936883)) (node (lf 7986667603) (lf 9297978763947629002798) (lf 7986667603) (lf 7986667603)) (node (lf 1153054011731837136) (lf 16846340214) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 30238650327059) (lf 1116982328389730334) (lf 882796794214907942) (lf 30238650327059)) (node (lf 1564861) (lf 7379481342685233922078) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8855401024664405458996) (lf 6510338135) (lf 6510338135)) (node (lf 140754200477928) (lf 8707610875103090622472) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 29140078370853) (lf 1116999922052169780) (lf 1107994367903711288) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 9297933724652820332584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 117661166649416) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 7674728317161321299980) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 8560027918612425900046) (lf 548875)) (node (lf 8412490009117514285188) (lf 109964249595968) (lf 8707800059272789360708) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 7379517376979811090472) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 138552693194836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40133315338245) (lf 3244369) (lf 738672806019235862) (lf 40133315338245)) (node (lf 59926403915789) (lf 1135024766928781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9297978762848117375020) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 137998642348052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 3441023) (lf 11006804004) (lf 11745222791)) (node (lf 103366241173652) (lf 1008885487811166224) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120885333) (lf 138550143057966) (lf 8120885333) (lf 8120885333)) (node (lf 112434676557187077582389300) (lf 1130538759554515012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100615985488019) (lf 954870334661230632) (lf 15838576696) (lf 100615985488019)) (node (lf 8389140541) (lf 9297978755151535980574) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 116560447045686) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 210014103650366) (lf 8560172030501967134728) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1089541) (lf 3359023) (lf 8560226076996030562318) (lf 1089541)) (node (lf 100617059360903) (lf 138551552344128) (lf 1153049061244076102) (lf 100617059360903)) (node (lf 44535120437257) (lf 7896107275837910876200) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 9298167936022699835476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11342585993) (lf 3539297) (lf 107762206408726) (lf 11342585993)) (node (lf 1062952877763674252) (lf 6420223621556246741008) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178546321) (lf 117659287601196) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090799) (lf 16845684774) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 9663963152) (lf 8707755005684329529380) (lf 9731940489)) (node (lf 105015642742935) (lf 7896161305839299887120) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154291384394) (lf 8855256909476329340980) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 136905775440087) (lf 138004547928172) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156136825323532) (lf 1135001672419213347) (lf 135253218738246) (lf 156136825323532)) (node (lf 4228309023) (lf 131951999451166) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 13422362688) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 1153051256106614792) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 91269397528596) (lf 11074117765)) (node (lf 57727112224777) (lf 14227767331) (lf 140753058562152) (lf 57727112224777)) (node (lf 128106595131529) (lf 8265105207707556298792) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579047833768) (lf 137997836550152) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1140957195) (lf 3260781) (lf 7674728322658879438870) (lf 1140957195)) (node (lf 1071961176664260774) (lf 9297933711458680799248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704818709) (lf 9298276000423524368428) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363565) (lf 16845946950) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704425477) (lf 89620801388574) (lf 11141021734) (lf 5704425477)) (node (lf 66524816023605) (lf 8264898036627138740254) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 9298059832039456702516) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 6125057697579801018376) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843345) (lf 1135002771930857507) (lf 135255903092846) (lf 1843345)) (node (lf 581699) (lf 9298239963929923944478) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1117009263874179136) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 7674593209172499939340) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 1044916484390191124) (lf 4765048839)) (node (lf 1400875) (lf 16913031292) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 810742495222071340) (lf 14027382927) (lf 14027382927)) (node (lf 68726792478765) (lf 85221546852364) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17043571204103) (lf 3252619) (lf 91270471270436) (lf 17043571204103)) (node (lf 8929043885775664726162) (lf 8264952072126085890064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667543) (lf 963865983540789294) (lf 7986667543) (lf 7986667543)) (node (lf 7986913395) (lf 138001863180344) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 774711505823563816) (lf 1153030367398641702) (lf 47832447049751)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 9298167918430513791028) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 107761266884616) (lf 2056427) (lf 2056427))) (node (node (lf 55528894341157) (lf 900827140072210486) (lf 114356994572344) (lf 55528894341157)) (node (lf 125908377182341) (lf 7379481348182792060968) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986864231) (lf 138551887888456) (lf 7986864231) (lf 7986864231)) (node (lf 3211543) (lf 8560181039900245147660) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 7674593210272011567118) (lf 1204357)) (node (lf 30239724216359) (lf 1597504) (lf 1153049061109858372) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 8855256902879259574312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 138552827412566) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 8707601875600417259542) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 1135043456478969976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192721) (lf 963864884029161516) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399415980) (lf 85222217941014) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9346855575561) (lf 94568939282476) (lf 891802890870915108) (lf 9346855575561)) (node (lf 1499191) (lf 7822320286348798918672) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 9150539919346505515054) (lf 6510256201) (lf 6510256201)) (node (lf 2023543) (lf 1130517868967493702) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 1135014319756378152) (lf 2097208) (lf 118208171532423)) (node (lf 499757) (lf 963857187447767070) (lf 499757) (lf 499757)) (node (lf 827427) (lf 136351656640566) (lf 827427) (lf 827427)) (node (lf 141304224686305) (lf 8560181037701221892104) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 6124994653782087483412) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 954873083104755784) (lf 8707908152260916215888) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 9298059825442386935848) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 9150593984532266614870) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454313395251101828) (lf 3260771) (lf 129752439291926) (lf 7379454313395251101828)) (node (lf 61026049810471) (lf 7379454313390888255504) (lf 61026049810471) (lf 61026049810471)) (node (lf 7718215763) (lf 138550008840236) (lf 7718215763) (lf 7718215763)) (node (lf 16040943791) (lf 1130511269750145062) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 954870333050617872) (lf 1044925281288912932) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 9298113855443775946768) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 954862082686713908) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 76974940848136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 107214061174830) (lf 130855843250256) (lf 1302559)) (node (lf 516127) (lf 8265096195010743402526) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 1080973869248479296) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8560036929110215540756) (lf 13221798021)) (node (lf 89464347826474012186542088) (lf 14362001443) (lf 140753998102644) (lf 89464347826474012186542088)) (node (lf 8560226109437932765320) (lf 8855446054063609479208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 1130512367248523272) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020005381) (lf 3285391) (lf 8560181045397803286550) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 7379481334988652527632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 819750793988456494) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363537) (lf 16846225512) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408787) (lf 10603749406) (lf 891803990382542886) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 6420241643651337650206) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8389369941) (lf 131953475846196) (lf 8389369941) (lf 8389369941)) (node (lf 8121131065) (lf 738665113464373256) (lf 8121131065) (lf 8121131065))) (node (node (lf 319523) (lf 12080021539) (lf 891820483057057848) (lf 319523)) (node (lf 1630403) (lf 774711499179786280) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1117010363385823296) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 114358605185036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 8560181044298291658772) (lf 11208302727)) (node (lf 7181033515) (lf 1008922877850550356) (lf 7181033515) (lf 7181033515)) (node (lf 16040681671) (lf 7896017206044386557996) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429613) (lf 10403037198) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 8560036937906308562980) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 819734301314039824) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 109962840309806) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 138004279394360) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 810740302842593320) (lf 9076734924254977064998) (lf 10256777044238822162438)) (node (lf 2056383) (lf 98966650126366) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 954863182198341686) (lf 1827031) (lf 1827031)) (node (lf 1711436585662906428) (lf 129751499767816) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 140753058463800) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 9150368779262130241576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 9298113886230101524552) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 1153049057351761932) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 114358739402766) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 117658683621440) (lf 8560226107782356140102) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 11274813480) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 136355548954736) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731907719) (lf 3391835) (lf 91269531746326) (lf 9731907719)) (node (lf 130303739125901) (lf 6715326490739862650896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271053890756624) (lf 1135001672419377196) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211051) (lf 1130531059885998102) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224988445433233416) (lf 878294295977984016) (lf 1107975676205924388) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 9150485859658302554128) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449786155080) (lf 9150593962542034059310) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147447) (lf 1130538759688732742) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 94568939257900) (lf 129755526299716) (lf 10134659209)) (node (lf 16980091061) (lf 1134993975837982750) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9150539923744552026166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634784) (lf 8781587002582412951560) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7674521155976508391444) (lf 2483200005)) (node (lf 31338833174565) (lf 963880277192015939) (lf 1153049061915164752) (lf 31338833174565)) (node (lf 114912455614661) (lf 131952670539816) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 9298240000213807661152) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885804043) (lf 3178857) (lf 891795194289520662) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 9150341744470226436112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14295916691) (lf 9298113870836938735660) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 1130534359494672422) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 1134996725959720976) (lf 1153052357497307172) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 9298275985030361579536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1116991671687970868) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 78074452492296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1288081174635470870) (lf 11678277678) (lf 129757942218856) (lf 1288081174635470870)) (node (lf 105015575691422) (lf 8265105202209998159902) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876069) (lf 14362001472) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 6125057699778824273932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 108861583835156) (lf 1543577607)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246156182241290) (lf 6641611587432091074604) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16040960235) (lf 1130533257969762312) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 3408241) (lf 1153030366324899862) (lf 774698310208405636)) (node (lf 7717953587) (lf 8855220860888101011472) (lf 7717953587) (lf 7717953587)) (node (lf 117112082825364) (lf 7896026214343152943150) (lf 117112082825364) (lf 117112082825364)) (node (lf 141303419314385) (lf 16846274670) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295670933) (lf 963859941058854942) (lf 91267250192422) (lf 14295670933)) (node (lf 516147) (lf 9150359766565317345310) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 8855392017465150701620) (lf 16980386013) (lf 16980386013)) (node (lf 140754200477928) (lf 7231871349203642138632) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 936857579513495608) (lf 1368227)) (node (lf 11953940565910847266882) (lf 7895981175048344272936) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676901) (lf 1135030259721961536) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 17181016076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 936830094138802196) (lf 13355835527)) (node (lf 15772000427) (lf 1135023662652096547) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 819749694476828716) (lf 16040648847) (lf 16040648847)) (node (lf 13429788191944845590572) (lf 1130493676355878932) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956875) (lf 3416479) (lf 1153012775078117412) (lf 9731956875)) (node (lf 64325255864341) (lf 7896026197850478526480) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 8855337970971087274030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867123) (lf 1130512371275055172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 92369916002344) (lf 1044926380800540710) (lf 12282159251)) (node (lf 1400987) (lf 9150395795362336374814) (lf 1400987) (lf 1400987)) (node (lf 6510338129) (lf 1116992771199598646) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606910172) (lf 882780298319167496) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99517145063557) (lf 1080963977066709046) (lf 17180819512) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 98967321215016) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 9298122893429356281928) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 6124994650483552600078) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286727) (lf 3473695) (lf 738668407972724750) (lf 286727)) (node (lf 125906229436549) (lf 1135014320695902262) (lf 9076689904751377694788) (lf 125906229436549)) (node (lf 15503794375) (lf 9150395800859894513704) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 123159530176596) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 3342667) (lf 140747421417492) (lf 1122313)) (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 1071978771065159822) (lf 8264961094718503436332) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104396091621) (lf 137998641856532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 3359103) (lf 127554355527716) (lf 10671480971)) (node (lf 103915996881045) (lf 900799095143661584) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 123156980039726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 1130533261996294212) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 11275624488) (lf 13288128568) (lf 12282159239)) (node (lf 4362575925) (lf 7896026205547059920926) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 8855337975369133785142) (lf 15101305041) (lf 15101305041)) (node (lf 210014640652382) (lf 140746615619592) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597579) (lf 3326251) (lf 17181032462) (lf 1597579)) (node (lf 127005338443943) (lf 131952334995520) (lf 8781695123058330501190) (lf 127005338443943)) (node (lf 57729259986953) (lf 1134999473396121640) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 9298122900026426048596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110510650499205) (lf 3408225) (lf 8707610882799672016918) (lf 110510650499205)) (node (lf 846771849111306380) (lf 8855148803294062952464) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206673) (lf 9150485875051465343020) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 137999715598372) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 89619861864464) (lf 882795694703280164) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 131951059927056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248956256328) (lf 100067638165556) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 113038991888536552793096246) (lf 1130533264412213352) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269907) (lf 1116987273641295907) (lf 129755660517446) (lf 1269907)) (node (lf 4362592287) (lf 116558836432926) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 9150593966940080570422) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1044909888126124040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 7231862348601457147924) (lf 11074084997)) (node (lf 57727112241161) (lf 1135017065582231587) (lf 1153056758496673872) (lf 57727112241161)) (node (lf 128106595147913) (lf 8855392010868080934952) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 1130494775062216712) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3342697) (lf 1107967979624529942) (lf 13624270987)) (node (lf 131404458746023) (lf 7822194185559232315408) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 9150593961442522431532) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 13154607172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3556941843) (lf 878300893987373086) (lf 114360350015526) (lf 3556941843)) (node (lf 66524816023607) (lf 756691603112132638) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 8265042163909842763828) (lf 2056395) (lf 2056395)) (node (lf 8121147509) (lf 7305586267904576503816) (lf 8121147509) (lf 8121147509))) (node (node (lf 8191210140077751713934) (lf 1080959579020197934) (lf 130857722298476) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 9150593953745941037086) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 963886874261880896) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 9076536751577721241612) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 17181081620) (lf 4764852231)) (node (lf 1044928033423917192) (lf 16107724912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415695) (lf 8264925065921484406828) (lf 14027415695) (lf 14027415695)) (node (lf 9224444023324234301610) (lf 738675560435449868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94567664820356) (lf 3228021) (lf 1044917584707518486) (lf 94567664820356)) (node (lf 12282388627) (lf 7379508356586416799760) (lf 12282388627) (lf 12282388627)) (node (lf 6376054807) (lf 900815587818078254) (lf 6376054807) (lf 6376054807)) (node (lf 1153054011731804368) (lf 2097307) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 47830836371475) (lf 1116999920575774750) (lf 1153029267886997542) (lf 47830836371475)) (node (lf 1548467) (lf 95668115193886) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 9298122882434240004148) (lf 794719) (lf 794719)) (node (lf 17181909224) (lf 747672312719130632) (lf 17181909224) (lf 17181909224))) (node (node (lf 24741763391493) (lf 1135006073083625524) (lf 140750776483896) (lf 24741763391493)) (node (lf 125908377215173) (lf 6641611585233067819048) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 123158724870216) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 8560172032700990390284) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 9076536752677232869390) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 524323) (lf 936856482417868868) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 100066832859176) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 123159664394326) (lf 1908841) (lf 1908841))) (node (node (lf 40134926016521) (lf 3424599) (lf 7231862349700968775702) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 1117015863829921888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192777) (lf 900814488306450476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135039063399416036) (lf 1130494776001740822) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745353871) (lf 3473791) (lf 135250937036836) (lf 11745353871)) (node (lf 99517749035156) (lf 1116971880478670864) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510272585) (lf 7896161322331974303790) (lf 6510272585) (lf 6510272585)) (node (lf 112434676557187077582258228) (lf 140750642962500) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118208171532435) (lf 963877533915988008) (lf 15972810808) (lf 118208171532435)) (node (lf 4094074925) (lf 900806791725056030) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 117659958689846) (lf 843877) (lf 843877)) (node (lf 1720439936224313406) (lf 8707745983091911983112) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 872488965) (lf 3408175) (lf 8707908115977032499214) (lf 872488965)) (node (lf 127005875364007) (lf 13422362659) (lf 1153051260267364422) (lf 127005875364007)) (node (lf 7047028805) (lf 8265042157312772997160) (lf 7047028805) (lf 7047028805)) (node (lf 128108608430249) (lf 9150666041026793046100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13490069641) (lf 3162467) (lf 108861718052886) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 6641584550441164013584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898621072) (lf 123156845821996) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194343) (lf 91269867438118) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697043081) (lf 10939924496) (lf 891802893958037540) (lf 114908697043081)) (node (lf 135802505322663) (lf 8265096187314162008080) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 9297978767246163886132) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 138005219033204) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 17181491270) (lf 156136825651220)) (node (lf 516151) (lf 136350046027806) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 954873077803057216) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 140746616111112) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 57728185999369) (lf 14228414548) (lf 1153056760107286632) (lf 57728185999369)) (node (lf 128107132035209) (lf 8855401018067335692328) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 882790748243132424) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3020005387) (lf 3309933) (lf 9076680872263355498518) (lf 3020005387)) (node (lf 1071952929991475342) (lf 6641611572038928285712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7852433429) (lf 98967723868206) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107217) (lf 13959913552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704687637) (lf 900809546275553310) (lf 135251071254566) (lf 5704687637)) (node (lf 66524279119913) (lf 8855193846986918133790) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 116560312827956) (lf 6510321749) (lf 6510321749)) (node (lf 8121147449) (lf 90169080578056) (lf 8121147449) (lf 8121147449))) (node (node (lf 15033680016) (lf 819754099167117364) (lf 17181818990) (lf 15033680016)) (node (lf 614467) (lf 9298275992726942973982) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1135023662652096576) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 9395699724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 81371645542420) (lf 79187223900077411688054791)) (node (lf 3154485291) (lf 963886874261880867) (lf 3154485291) (lf 3154485291)) (node (lf 16040845521) (lf 7379508371979579588652) (lf 16040845521) (lf 16040845521)) (node (lf 68727060930661) (lf 1071941932861472780) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25840603766799) (lf 3342711) (lf 747687701855387684) (lf 25840603766799)) (node (lf 1482805) (lf 8855247882485865283600) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1008901980485582894) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679219) (lf 108862053597240) (lf 7852679219) (lf 7852679219))) (node (node (lf 10256632915856606773254) (lf 878296496611885096) (lf 8560226090190170095654) (lf 10256632915856606773254)) (node (lf 1564851) (lf 8855220868584682405918) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 9298239976024551850036) (lf 778271) (lf 778271)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 12215148598) (lf 1107999865461932088) (lf 88253503491431971867082756)) (node (lf 1026937276696404162) (lf 95668786282536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927751) (lf 7896161336625625464904) (lf 7449927751) (lf 7449927751)) (node (lf 3277079) (lf 8560226075896518934540) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 9529917454) (lf 1335429)) (node (lf 25841275035655) (lf 116553870213155) (lf 1153051260133146692) (lf 25841275035655)) (node (lf 1646665) (lf 9150404808059149271080) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 131956428636256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152082650513412) (lf 3293529) (lf 738672810045767702) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 1135043458626453624) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1513271053890756680) (lf 1008900880973955116) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135037413930598572) (lf 137998776074262) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361898509) (lf 136350381572163) (lf 1044925280483213348) (lf 44531361898509)) (node (lf 31339772698647) (lf 7896107262643771342864) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967253) (lf 9298113871936450363438) (lf 8120967253) (lf 8120967253)) (node (lf 8121147507) (lf 1044943975603830854) (lf 8121147507) (lf 8121147507))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 108864805060676) (lf 118209782210711)) (node (lf 8389107757) (lf 1008893184392560670) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 138550679928886) (lf 876647) (lf 876647)) (node (lf 141303956250849) (lf 1153030365385375752) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 82473304375316) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8781695128555888640080) (lf 8486322021408760414342)) (node (lf 5436416009) (lf 116559507521576) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 9298167937122211463254) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3309923) (lf 130851950936086) (lf 1138699)) (node (lf 61026049777679) (lf 92368640737296) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 8265096202707324796972) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 891803996086911014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 9076843009546522525732) (lf 1543675923)) (node (lf 1107989974220161174) (lf 9150548910053085855760) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 963869282075672628) (lf 1810587) (lf 1810587)) (node (lf 1117028513516142806) (lf 7305541231908302716936) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 34636696838159) (lf 900815587817930787) (lf 13959594064) (lf 34636696838159)) (node (lf 12819292335) (lf 8855392005370522796062) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1117002666804314176) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 81373255860236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 747678909788897300) (lf 7231862348606289805445)) (node (lf 10920940896786378440712) (lf 14362632278) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044945627757707400) (lf 9150593959243499175976) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 936833943771676680) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 8707754997987748134934) (lf 9887652990688889487364)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 7379517380278345973806) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303419347177) (lf 15838961772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283283) (lf 13087522846) (lf 936839987327336486) (lf 117110136283283)) (node (lf 11511308769138242388008) (lf 94568603549726) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 761941) (lf 136351522422836) (lf 761941) (lf 761941)) (node (lf 8121032761) (lf 1153011673687425032) (lf 8121032761) (lf 8121032761))) (node (node (lf 352291) (lf 12080930868) (lf 936856480001851448) (lf 352291)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1135024762163740736) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 127552744914956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 891794097865015316) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 1080980471888609364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624729743) (lf 8264952087519248678956) (lf 13624729743) (lf 13624729743)) (node (lf 13429788193594314408036) (lf 16845488142) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 8707610890496253411364) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 7379517363785671557136) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 7822320302841473335342) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 16845275192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044239291965446) (lf 810740296400142376) (lf 1153035864956862502) (lf 10256777044239291965446)) (node (lf 1466539) (lf 7822230222052832739358) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 963870381587300406) (lf 14967038111) (lf 14967038111)) (node (lf 1711436585126035516) (lf 130851011411976) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 99517413531813) (lf 1008906378532012067) (lf 129750157590584) (lf 99517413531813)) (node (lf 1026937276495052932) (lf 6715425583125804515368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 8265105225299742343240) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 6051198666989325418510) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 127552879132686) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 123151745286179) (lf 8707800060372300988486) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 954855485616947240) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 138554572243056) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11342520455) (lf 3490139) (lf 747680005273993238) (lf 11342520455)) (node (lf 103915460010125) (lf 711647910256951312) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206729) (lf 109962706092076) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 137998776565782) (lf 7584211047) (lf 7584211047))) (node (node (lf 1225023080250851340) (lf 774698303698001936) (lf 140748494667812) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 9298059812248247402512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145634376) (lf 9298167915131978907694) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 7986896983) (lf 140750777180230) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237129) (lf 11543085091) (lf 13154287684) (lf 1237129)) (node (lf 16980091053) (lf 109961766567966) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 9298113876334496874550) (lf 1892581) (lf 1892581)) (node (lf 141304157569248) (lf 936823497069035528) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 675621315750838292) (lf 4630683653)) (node (lf 22542605918217) (lf 963880284506996808) (lf 1062963869054238800) (lf 22542605918217)) (node (lf 128106595147973) (lf 136350717116456) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803241) (lf 9298276029010826690656) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3211625) (lf 936831191234314262) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 9297915697060171284496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 8265105209906579554348) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 137999850307622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161191059) (lf 756694358199435294) (lf 140748495159332) (lf 14161191059)) (node (lf 35737953558581) (lf 6346436652957855711262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 1135006070465888308) (lf 1826971) (lf 1826971)) (node (lf 1117028512710705334) (lf 7674485120582419595272) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1288081174635470862) (lf 13087653934) (lf 130857453863016) (lf 1288081174635470862)) (node (lf 1441187619047702584) (lf 8855401012569777553438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 15033172032) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 114359142055956) (lf 2617319431)) (node (lf 128104447385737) (lf 15033172035) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 7379481350381815316524) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 1130534357481406472) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174300680324) (lf 3457393) (lf 8560226081394077073430) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 9150368766067990708240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 8264961095818015064110) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014928) (lf 1269876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283269) (lf 963877533244899358) (lf 140748628885542) (lf 117110136283269)) (node (lf 516139) (lf 9297933719155262193694) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 9150539922645040398388) (lf 16980353237) (lf 16980353237)) (node (lf 140754200477928) (lf 7305658325498614562824) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1400995) (lf 1008913530995081268) (lf 1044943972181000248) (lf 1400995)) (node (lf 11953868501719538221060) (lf 8264916056523206393896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 1117024657037197376) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 936825693676175372) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 1153035863748902932) (lf 11208417415)) (node (lf 11745452171) (lf 1135023665269669972) (lf 11745452171) (lf 11745452171)) (node (lf 16040845455) (lf 7379517379178834346028) (lf 16040845455) (lf 16040845455)) (node (lf 13429788193594314358828) (lf 747682760227078164) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 96216999387271) (lf 3441021) (lf 11006312484) (lf 96216999387271)) (node (lf 64324987297813) (lf 8264961079325340647440) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 9150485876150976970798) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329415221) (lf 936856485035114564) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642899) (lf 92363473551400) (lf 1153049059096592422) (lf 14429642899)) (node (lf 2056363) (lf 9297969747952281223198) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1135007169977516086) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153060609606910140) (lf 891787497708126216) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125906229469349) (lf 1116992771199516707) (lf 140753998102584) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 7822230227550390878248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 9298167929425630068808) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 82472901722126) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p39714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x408e80c811b0112022c0cd92cca033182c1ea84670112022c089805b010e01642368e771cea408c80c843d082a119423484fb09ee40942a592f921b2062c80b8c0d0e9e09ac31f8d88a047016c04580890c160f5402c90db082a066c81150db880a066c9784fff91aa211a233c11b08ce01748588c3380ba018402d8ffe88cf046c0308c33234630cc02f806108ce451280ac3d307ed204e1e981db00aa00aa233cc3310260c54089806100b6119c80d81dd00b208e430481c3022211c40098023033213f425c91970b5a167c1fb44679866018402d84672035001e17c800688cf01846198ecd1d96204c8cb82c903860c54044808b022601642338471021240540cc81410a96161c0e75015a30e066c82e83d323523b3476581dd00b205fc015805522060be400391a50892175c80a854b09720fba80ac44925f21b748d74007800e00042f287570b8a45a2619c813062a046c044808b0226017c02d808700b20f5486d92cf25f6458c80a81c30222066c009802320a6455c0cc84e309f610148ba874f22e60fd42eb85df0ec6099c61952fb862a4bea86dd0db2027046c02f9013228d4c0e2eb83eea5e7176c1f752b58bb60fda8b9c4c7256a0bf48b9501380be016c80950db9026046c045811300b6021c0cd90db203a0c5402c81dd0c1608dc1ea919920be462497991b1260310fc2eb825b082a441427184fb05f246e43a792b5098e0fba95ac00500024ad23f2c8f70fc94bce7678ed103860c5402c81dd0c1608dc1ea860f25bf09ac02a847708f6042401581410a9601542ef83f72577156c0e748eb8f6a23aa86dc8130226436a958c46508d213dc2a551698c3e07cc97e88bea1b70c5402c81dd0c1608dc1ea805b010e11b480c8e771cea10f420a846508d213dc2a58587095e436413586dd204d43662ef805507e53ff6451886e90274b7c18a811b00ba017c03080591ffa204c86992cf2145204e08d80890116017c0308059033643648b491dd03ba08e430285ff2442204c90e50d98236022c089805f00b60164967901520a6455c0e181110046066427184fb25761d3c8ba4ffda5be0c54044808b00ba017c030805925e63ff485081dd0472182430285ff21b6436486a92b121793ff618a92df25e6017402f805b00b24b3c2368ffca5e70224045819b25e54aee26692baa56b054495a8522a5ff224c97ec8f710194ac63a692b0a5e7017c030805b00b24bec80d914520ba461c23981dd047213348d485ff25e6469297dd2cf202711b480952df862a4b7a409c75725611ee63dc8812a5f3161c25740c98352032297bc113039d4b7e08d805d00c2016c96f811b0112022c030805b03364b3497b810f2036408c97852cd80be018402d805900120014000901d2346451c82f918908fa077430584cd236a08dc97991b104b64b3488252f783360224045805f00c2016c02c8009000a000497b92f1203645148c3905d08e6077426691a925e646942ff823704b6440c966c5d105f24b341f152f3801200042e185e50eae4bca978c08b00be016c02c83d508da404c80b8ff90c16133420a84e309f64bc481252f78226127c0e7502380120004236846b0886405c7fc901f20461d5c26685c30bca4bca97ac5c325e7187c95783e2a5e31d3c95d52ef8a464adc1f152ed91864bae46a8894a5d30bf46af51cd8bca179c8e652e583ba4b92973c1f900554b7623692dca5cb08dc2ff860b08ad4b8e011819890031a6c16847c390021f0c970c8a50afd4b7e8588fffa15e11b47ff52dd88d60b4296dc609046d4b660ee8238a5af043c16852d582aa056c01552d39d9e11b476552d184f20b42960d2c10afd4b3e0ee860b04711f4e47687d2a563179495852cd82a221b43f3c8d50fcd232e47688caa56b4ad43f252cb8aba0e743c1c7690f054b2600480010a4e4adc1ef52c791ee21a2962c60b046d4b0e3fb88a6905323f441452c191f6229a447c7bb111d4afe43788a310214af6321845aa577002400083df2573148c95bc869256b23dc44952b3907623cc3fc52b1801200042e183e10c3e4abe43488f7117d339e1d483b319cd49a62ce92691191240638183930ee91b1e48086c691ff20ec47988fea55b09e416652ab8bf61912327c59f0e711936326859f0c9d4aa63df8902a54f032c334929e920f180439c4901920e242446d48dfa52219cc48086c70f7b1ef446f5291872a4a42952d26d11f14a6e1c8929aa5470cf41bb82d4a543077c0f08382a53f09e4156529d902a23d4433529b8ab21c0c3ba528787464a1a08fc7bd0fc2047a94cc85b0fef23f43fb4823a5120f023d3c7a7104609da94bc1f707360a9a94ac3d707b2152a949c14509b54a462ac86730eed4a3e170928d84f20e6c1c1528b8ab206ba944c8fb10b54a1e16c8324a50b15643ba528390164a0647a8814a4ff49941ac527d9226218e1e087c18f82218a457c7a7115e167293dc90f10632384418482d921220b293cc4b909b523ee47e88faa4ef0e9c1e29275837e49ce42c927192122002937c911101322ac404526d9212241a935c39b055149a647a88aea4cf0f14932c90712122162931c3a524c30e2c1e280d324bf21840d887bf8f7e1ff292ec0d30362047c1e4c7f711fa1f7a1e3ccb301a62ca21acc3c906b20f1a92dc553071606ba92cc569074e06f292bc45f0901) (ReplayFast.packedGroup 6 0x1d349959315a62a187a96dc1dd06624b6a9fbc7a910e94fd62a08506a7934f240ba53718796170c9b853f3836a073a9f8d299077d4fbe2758c2ca7830f349e05347827e152a26ac4d5268d4fb60ea82b704390f8e1e583e2a7d711d42a553e983aa087a9dcc1d50bd64ee29f3c11501294ce603f81dd06624ce29a6c5c10ea24d329f2c031012d4f8e084802aa7c317a49bc53a989f24ea29efc47b0a954f761ea808109f610529afc06926bd002e00580f6a797014c1f945f58486017c2fa8749279545a62b39168a7b713540d1448987a6175c02483f2890b121429d8488a7b3090c18c881526551f5647a87d4909b242442683628fdf1fbc46a87caa7af18e42dd53938bfa4e4a9eac137099a00fc0a853d38ae616329e2c4eb27894f4632e86cb0d254f3e2c783fea78b0f3412185f7278a0c5c9c552c583ba4b129e6c0ad15ed4f2e99586ed0e4e23bc40e44e18e620ce226ec4dd0a6213829d9c06d27654f263f9885711314f1e398850287eb0f4c1fa53c5a70610029e1c5410a7613f29e0c4eb08014efe2ff825d089a4e629dec03f099a04dc1f1817510ce1fae47a87eaa777012c0b045958b2a163c9dcc317043d4ede2a084fca76b0f4c02783f2a76717cc9c1932b83aa4caa434c869099a23dc4498526a763194c33c53af826e05d29c1d38310f54eae1ea85d5009e4eaa9d6c05d012d4eae21f83f2a727175c9c953a989ea152a9d3c5750a9514163f788d50a094e9602580dea74723dc4349376a74301842f9432b86560cbc1c1539f8b1e4c429cec43f0c9123be42b88ee916323dc458859c846f077411b48eb806a132c9bb870b10df23ac437539b8bfa10fc9ccc5d70c954e5e0018174a72b075402f932b8bea4caa04dc65d0d25026604c800101354e4e21f8644a7231fdc401538f85020e0a98bd31710d14e3601a9376a71707542fb821ea7130c54271873c8be70f342f984e908014e1e02981a2918f231c40e5363862e1d4c17e881526c54e162f583170eae4d8c98a937ca707228c40d538190e6219a9bfc5b10d714df62df861ea6f7187c9bcc3ff260222f29bbc3cb0b9a132c1f153758f9e215c43e83fe87fb0f341fe4505879a21e41fe45038a0614e42825373897214029b8c4cd07c54dbe9b38174a6db00d404b536b80964cc2463c857118e186a9b4c3cd080205c49b3c31310f14d969a68061118a025c3e6c8a30f990cee303807708290ce619c836f06754bd60e992f4a6c707549b047d991da1f629b0c5eb00d2087a9afc1d5026e0c5c10f817526bb2064189c8d50fdd0c3e1898367061d4d6e2b383b526b31e2c9abd26f03794d562ba840509f94b1604192c4a6a706142bb85008d3311242eb86448d2b1a5469f839718d91a561c68387071231ea2d0c6990b421a52415c8e110554d4638187051b9d4d3e2448481018e04429a6c5e90c3d4d2e2ef8210a68f134c2a5423987720eec11c5345876e0cca9a1d343268a4d1a9a4c59f0b421ae29a3d34323d14d163aa923890e723d443983fe83e3074c01c828d03e14d0e3ab875123d94d0605f8110a67f02fc070473f8ed21e7239dc73b0b561cfa99ed1b3236a1af48d8533b83ba4ce6304823887ef0f4c2ad83f690ab244c1b1886510a94cde486884191e6210299ac2a9056209ec06f53338e721cdc19884fea66302fc06f532f8352037a812c4bb0df5239647b88e4a037406c812532d83be09ec015531180c24c42995c319043d4ca600f85baa64f17dc1ffc3cd07fd4c9640788e991aa23a2991c2e107054c860ee86050b754c7e94087c6a63b15cc241531ba6362bcc3808aeaa6371c0c3828b34a6330254406c80d262f23dc3e45315a50222f2989d30111114c461e683ff012a4c3e43988f50f8d4c3677b82f91d194c2e2dd876b0dea152a984c5f90c8d4c1e1b1885912122132982c1d3257e07d2478c3a507811eee3dd88f087c30f2c1f043fb879a0fea980c8f510e54bee0e981f0a5f30f2c2e1842b07c14bd617c85c5007a07ca978c5c3085e187a977c1d500d20c5c10e881586a6205447a8842a5bf09e4062811081cf06142bb81c681c7038c00980e688cf0e9423352cd8e361e1a964c57f23df0f148e1c8a9115621828bac7690abe1e128b9c4cf035d1e063b487808f57014c1f847a9801e1eac3d451698afe1e3486dd26d11490026004800125dd40968c5874f2385406e3ab874b232530ce2ec825b0c911fa62e281f0800f001c08d805d186642c23dac7b50fd130ce619800782360184003901b2345408e2bd81cea037001c030805b2036018400381c30226073c2c591aea033002400092f4a0270ba41c1484787aa110c2fe84148f630b8419a4007800e404a233c38d0789022e04591e90e9647ba045c7570e9e48ea044d2fd1089001e80c860b03ba119c08d80890116016c80e902323324094198832d065246e48c48ecf1da20f5402c819b031605f482f84150e9e11f421f91b5236217b400391050bbe015440980c50706436c8b486bb0dc6188415088c304221ec4177884706a545a68dd87630f35436e1ce839f0421409680c811b2046466402d901d0c1607741ea808b0226021c02c92cf046e066c82f91892602070c7678ed107aa4b7a44ac7b1112a148a811c11b00b6406480e81c30116044c8118331231246e40cd905f099a1d3c0e7857b2591)) (q (ReplayFast.packedGroup 6 0x426447e80f50086067c882887700ea22847fd900d201617a4275806b080221e498092eb117a3ee409680b5162e401c11d84950eae18827dcc5250eae401a450c87700ea426447e80f50086067c882812d016a08ec881908b00ce13ac58b83fd10f24c0488390ff25d622f43ab8621092a149243bd09911fa03d40cf81a1025a22847fd8ff7200e403480188772015228688284851142423488a9045222e43bc99385f709d604dc43a8b1711724b1c077886519f2444c35993ff1bf21b0c88c48a1a122018c45090f321ea410427585e9026e1d5c1fe8b1710f20c4c97593af0a4a0c5424a8df9117203bc3598fb89143018c18b88a1048a44ac825932709d6447643c8313275d228618b9365225641243ab88a1225a503a848d0912066424c8448757048a17ac99382b12602423c45e93ff26fa425287dc31726c9426603b88f511e603d4021812d04c602d2807c4871f8f030c06f4fb999ae05b467c48fda20a3ee447e4fbd8da219127dccfb91f793f0612e807501693ef69fc91049f7303d4021807728253ed617381429157497487f47d98fb21eb207acfb5033e441447e80f51ff6403c7de900a81eb068407a9411220a3ed447e819f11d64ccc26c81a128223ee44558fbd89d63792455d121115641227dcd08f206622ae2668de281eb44140cf8fb51156121407a81171f7d03d647e8fb900c6068488184eb162e02b404e81cd01ea181411b831516313ee67dc90932122423c2f4806700764e0497c48aba20a3ed447e819f00ee0cec47a81a1067222ac03190fb2132045c7e18fc11f8e448c7de50fba26e43d418f9172a13342648899045223a43bc1e585c3063e4d7284cd09921e2410487d83cb0b860c6c9aec4ed2779426618b8245279a3032455d093211a423c84c90890b86019445551238b8622aa47ec8fd00ee23cc891500f9ff601dc19d88f5201e400c18f84ed0672360a8b9c4ed1b053f1612e86489f6b505402481a111d64ccc311c4db07e11886311858f0c412c6627583fd10f20c4c9d7904281eb068458c811701ea02b47da908921ea43bc8b993ee9f6b019c993887d103a422c87f93b9220d2c667dc8fc51f7a3ed47e08877848a0c5c275935c81eb2c5c58c80f509d6422207ad32709d621dc3ec80671f7202e4274935b01e9505e05c87a8a82b01dc0249413882a167c1f9541180ee23caa02c1a109b54fe62109102a7b3175c1f952a3876e4a8a9e7c7b310354f2e9e783e0a24710d42149122a78b21641e1512da7fe44b29d0c461090d4e162e1861ca6d3180c20a5365a64e4e0c9c5534d8bb60fca999c5390a82120a966c46100554a1e18a8740a4bb441c8b9c24521d92426302823491fb10a4210912091d714bc47548f78fce003a47ac60b082923ce2fe841491db1d5c15848eb8a66120a470c55322e523561e993ca9177182499948b980d64da245bc43111d522d6213936491670e5492e48ab8bd64fe2454c05f27b1228e03693c4914309149c2489f88464d322fac3190be9165603485948fd3074c3f4489d8ad64b320fac1d303e907be0e981ee83e7074c0f943dd87960f721efc3cb07bd0f961e583e491370cfc943422183aa0882200c3cd080108760ea821c8437075410d4403879a100a432c42f28091ffe43287fe90ff22ac43f406f915601ba42bc8ab11511ebe42b87ae8f6f215c3db484b90ae212a3edc8570fb51f3e42b87ce906b228c41a47b391461eca44bc8a3112d21ee451887a8fe3228c3f8482191c220823f0c8e10fc120ee479883a90a723f4429482791fa209a440c909110120f6484883c8f8b23543e2485191da2142446c8ed1119213e47b884e906f23d441b482591ea20923d2c8f50f49174e45d85d28b3b22e42ce4887916e1672442c8b50b39220e459859c8a5b22842964881913614b243fc89f0a59214e44e852c88bb221c22e485191061172427c88108b920de43f845c906b221422e436390a60d8a419c85106c5209e427836285bf20dc16f482590660b7a3e2c83505bd09de41282768f5f209c13b406f8f8a01ba007c7af001d1eb63d6800e8f4b1e9400747b38f66003a3dbc7b7001d4e2e036938a86770f5419d534b884a4e8211cc1dd047140960ed934a8b971dac81241f18b9607c2993c06d264d039e0d280e6a5eb092c97a47ab87a61eaa979c3d325e54ad61e992b4a6070f4c9814c338bfe30ca0a1c1a702851bee3b586fa850b077c142423583ba08d2119c1dd046508460ed8210841f076c107420b83b6082a106c1db041908c60ee823087e30f4c1f846678eda199a3bfc7690efd1df63b4877c882b0f5420a42ed83c20bb2262c3d9098908260ed8208838f06940e347858ed21e12942c39925090fce1e983f287df0f4c1f752db80fe4b6a9eec60727b94b3e04192cea1b30f4c86c540fa1e644842f582b0a81b0ddc1b88334a62b00ac2d6823491df05ec01542b1885e23ba10fc5eb03aa4c5410f42ab85560da4158540b8a66121aa04c6b30dc5501e9bb92b70a4d4ff635e8618a6c314b41b193fd113d4d7603481d5275e4d749b05371885e4dc2a02c03f26e1500e32e868ea803012422853ff8bb64ed2947c3b7251d1ff63fe836327fb22ac429481d90ae20729dcc24527714fee29884fca6c7197492b48ef807e4bc495793708fe709149b147278e4e23bc3f953f9848a) (q (ReplayFast.packedGroup 6 0x982114c22904c10b3e1698371059d54362ba817f0a01542e08286b305a1352ea858d4b068e3492a85c34d067e36220e0c16301d20702a84d40d0599541e1e09505a4ca1e2aa81c82d057154063048232a9ff154448054fd8982050aa7dc5310a0153a62b783b50e4a53a2a7cc07b046153de9628484a9eb1a8ca79c3b50ade1e32a78c15302b200aaa77c461019153b62ee820ca9d70514186537f8b564dfaa74c16d0f1e49bc0e0480181d22002a73c6a30f11520e2b39482a9cb1c2447f54e3844a00aaa70c4a90d66041424354df8c7e09aaa6ec6690f09536e23080fd019153661169344a9af1a2434185baa95715aca5554d587521e2aa69c905291553461c987090ee9533e0fb82e3061151fe2b683b50e3651fca4554ad873e52b2a64c0db299153361a583c0a9971a8c3c654c981b200aaa63c1f704c15316170830ca9871c540b18338a90b15bca4254c1878252fe9448776a97b0e7ca5dc793297315743c054b782ba136a47fc39311fe1dd2402c841100952b62ae94aca96b181411954b3897a050aa58c23f229152be07f82caa95b1e54a4d54ab8e361e2aa54c399294f15643348776a94b07dc18554a3897213fa99bc2150f164cdc19154a1881e16eaa4fc21506451b1e35186c6a93b10440c48502a9371a2c3c146c78d8e1e32a4cc3b50f1649bc0df54978e3a1c9471c48ff91fe0c0aa4ac90b11f62402a49c3770551524625c84d6a91f032c0d9548d8aaa1c043ba548b8e024a12a44d2a50ee9521e392878aa90b0ebca41c71d0f1552060a781b2a8ff4a943c5547d84fa1a3aa3dc4db28f3135ca3bc053269951d60b18715066d428611182ca9ebf17641054f478fc2201a7a2d0a11e8e01b40358f449e8f42847af80691e8d428602e805f00c24282987c05f084a17dc04b930f08014ae6266803f25720f8aa39c5d9008e0832a08c44728214e762eb939ca8e3514c17d8088a8df0104a2992bf26ed04fe09f802aa6e317dc10e500b80f6402a003c007012d1b4e3698648a62f00c49f2931726e13fee2688ffa921301ec48448d58bae2352a16c031086250b2a36c859078907be17c81eea8b3177ca2c480d901a07caa35c011041d51a62ef8055284d519e11a928f046d51963e68090a8c7013c1f854618bbe015480a5311805e4c42a2fc285070551763328284a7cf00bc02d93e6800f001c04c545b887a4362a2cc05507e95066a0c81f2a8af10f49da487390e6202aa2ac5d708924ed2a14c25b285151162eb9444a7bf11dc9ef545385f6514a98fc5f1005e045498f54538b9e07caa28c5d107c1513e2f7802f02364c42a26c15d0619512e1708336811302241a95419a8320542a24c04f27b1511e2f8805f02324c7e15b8095263e0872a22c43f07e5510e3058234a88317bc030802f023650fe1ff943da61e024aa1dc7a50fa2035a9f4c069062e4fa2a1cc2e1076e0cdaa1bc52f0a0150d61cd929ea867057493c543182fe050aa17c5d904194e9e25c93a68f7301042e8942d05f221c43dc81f2a85b13341f1542b89d610842004fbd8bf23ef2a14c5ff0bb2509e11b8235041e4a3c10654258bbe083aa11c049089602d2a10c5df04194fde24c84eb112b225443c43cd826e02e401b83cd27ee1262a0fc047041150762ba84fca83701dc22380b4a8331f9c40753cb8092113405a53c180be091c9f24b398c16041411a4b37966e2ce4806c5091665402e164860525b12426164890896330ee419b449980d64f0207ad0050932402c12e80750bfe08dc18a80f5082e06840cf900d00ce2c64845537b80764dea419c82b10654dee24d888b11124b1c98093caa0174dec033910507f203d420b84510092441c80585e907fe21e498092eb117a43bc88485db202a131c0cf852309d6422aa09c6c12215503e1708308a7f3182411a53ef85d2172a9bdd37b22054f36485878ca6f703d4220937b220d4ee614085baa6f706840cf937aa70314e42a08486a6f7440487f908b2086219443687e727aa0bf48864239847245ca9aec5e90b864dea957c5a90d1d45ce2bc81c68183199406082849fef4abc30c44998932401245cc75b2221126687680f5082e067c9ae908b03423fdc2268447015e4c9c880887510f24bac2759043117212648b9535d81ea067c7fb900d888e440a7fbc417115640348458ff721d9403687688ab201a402c883500d80ca105c8818441201a441a989c5f90baa1b2c3234499a20a12642888517165a23ac99984d8917317dc1e6806503aa04dc01f87a901d622e2805c7572015497609b88b8a2e713342914499a64e4c4c24c5137a58e44b601f84cd07bd449e9758878a13317cc2749098a24723ac9e950f58fee496a877c5bf0d86186284cc87925d61492822c069277121a64348864a01b17ac82288bd250206842f5900d2772423c1589032a123156c26c508d82ce1ea2822c61f0b82170c893500da22e17ac88990450562402e3a8911a82af055c0a150078b821d4c30f500380764be27fdc5cd07c53fde87d90fe9f7313b488748fd8af20ee40e348a19ffe003a43bc0370fb31f6407b40f5a13223f407a8043033e21dc4508ffb201613ac03581a1025a3fdc7e0900720060c5c2fb93af26ce1002450c877213223f407a8043033e06840968fc12206422c03384eb07fa21e418990ff21da410c18b93ae90ef) (ReplayFast.packedGroup 6 0x4c6497d555b849e0262aacc56f037d555e2ac83990eed555693983c2a887020ca2155539056217aaa8c1a5039d553e254813491ef23dc0a848a3884a228aaa4c4eb261d551e2fb84029e2f024c1be853f06e615147348f171cea0454724807300ea01dc74882cb1d9613fc27595459d563a441b98379034a3b0c1998317170e03bc66e4f1780e201f403d80791c923b2c7558e91084a228c7614f039e0610bc78b4f039df6108c7814f1788363c5aa4cc5a50b4e00aaa20c5db0092112c1f9543d87aa120a9e8c3d509013b8e0c58731066d399e2b7949893474f740d1498d8316068a49bc42508623bea49ac033005e399a2e2c9370a1224d21ffc4cb1319026e2ed809a800f00bc003412b80c21002053c65d2641024e73480a71da63b0c3ab80931c9200bc127843b000e1f243e692c725fa231409583d307aa3b1c76585e925e104ae3ab812b1d8e4ddc76f412b834e06a440983ff1d4600ac2e281dd0c3e17ac7554093814e3b4c76187571cd2024c4d18ee303b607747518eab04c600e42e2824b0bd6260c30f88bf117a4b1c09583e11d9611047634ee3814e3b4c761809313463b8c3ab81a7035200ac1e983d51d8e3b2c2e181a1033e3a0474884eb25713b8e0248047008a3b1c7518e8104961ee24d1c42f13463b8a7e2c3d307aa115a771c417085e29369a68ec69347012476348b784020a9a1ffc05500a63a8c97a8e80814f069c0d480a707fe00ac1e98ec70a6e151476f84d70996294a328c0610492025a221c243012d0ffe04981db06d60df415385b50baa268c349412b83ba3aac03685f703b63a8c0d381a525024c0424c84011d22138c0cc83151d8608f49c540a7812639a41be83730032005c01693d11d8e04ac11d80a71c9210c432883ff0bf217fc2fe85fb1d560b347658ee300be5104a1e934a87ff392476384310db217543248647088622dc765865d00c23b6c2f783ff1f8a21d2328d3d11d8e029c7248431025608ec01680170032024c2ea95450ca21b2c32e9313116f16ec34787430dd61dbc76f85cd116d194676383cb0baa14dc1bc85451db6268c3238ee70eb63b7c26b86fb1dc6173426593770dda16ec2f68a4d10ce194445755458a9214fc2fc85fd0901029e04993d1025608ec0534bf18b521a5a053cec7008e0114740836b06fa0a9c73485370a8a133426c8bf11d9e10a4aa48de301a6029c5904bf18baa14fc2a286d9089e19242fe85fb1d963b8c27e841b09d237ba095c0930baa0df41b5812b0d9619745f88e49008e5196153869297e304ac04985d50cba1b2c9e88bf0a26f10c43e48fc5a58e4e3476f4bf1810e3b1c73485370a8a3f143498e8100ae13640fc84cd186d04ae9e88ec7005a39a40958e4908622fc47e2c431005a0144751945110e21f3c0034bf19d02001c89b87c882574f4476380930baa39a41be836b0a6e15140238045054e3a0426c84cd28ca1b64227812b0bfe3f12095cedb06fa0dcc75582cd025639d415b8bf118c602940698ad8a8cb4f4476380451d0213342a2853709b2011c7348ecf186e3a8c740837d06d60dcc1bc81a9034a029412e82cd1d860c2408882f91cea045c57453d1812639a41be836b00aa0a9c9e85441835206940898115022239d2a16c31917ed4f46a1680491c92175420b8449087e3b3c765944127a23b6aa16c0530a6e151426d930293471b5c773409393463b5c73480931d8e012472480551d4600b41be8373285a109421b843b1d963b3c769846d0bfa4b7473a805b022a519411d823f046a3aaaa16c0491c920154751802d0b9255140f845c984923b0a049ce691dae268c01685370a8a0f6c2e49547051a3a8c02380511c923a0426c8431285a133443887cf01a6001c0498b210476018402f805b1d963aac59c8e74aa8f268c1b5837d055a553c0288e8107b614dc2a29546aa9f39a476b89a3005a0dac1be82ad2a92392475185c91d8609240f888111ffa10c41f055499d460114740954905f23b0aaa4c36b06f25522aa6d30507c1552e20b8098aa930c24638554789b21334655546583e25194408554590221f340035543884a10dc789412b83520694095553d8bfe08d2a9dc3d50915268e1b5837d055a3b5c73489a31d460a34a9e49a39cd23b5c1b5837d055a069c0d481db1026550c0158ec704760f542e4803b1d96268c06989312a8a28cc1f080b110e239243e7953aaa8b107420f8ed304be3922aa1c1a7035208340ed95418b4a00aaa9fc3a7078554f60d381a91342268c015412b82560442a9dc061012954e62af839d0f01225627488950be554de305808328d154d61118268aa6705740d14b1d8a2a145c58e5531815602a455a552f87b20f5427f552d8bb6135aa60c551298154ae2bb8731032e1402a94c3a306420f0ca93c84110b954963b686630a9506560ef81dd0595057e0af84dc831f063c0ca802aaa47159c2a98852aa4309fc168551f8d0e1a042dd551d8aa61b3aa41c3af29054b0e2a986cf0a774b0c2bf42978a8214ec2804293852e0d6c149551ba4da49c41da94f3037e1a6c074848aa7eb15d49fa848aaa3312e42ba840526aa13fca8bc71502c64d6a367c39501a606c204dc6cf013554568c284311ed5544e0808411090954462cf85a90d2e1b8aa6fc0ad29bd52be1b48365044a52baa87cf532266091c87b42d3844a)))) (q (q (ReplayFast.packedGroup 6 0xd141ac4ee7837e3d1c09048f7817200dc47b4edf81d206fa76dd0db0f153b3e1db90a09d9714bc29c94b69d8f060c1dc83329d870ddc1b381f705513ade1cd949306153abe1cd81f729265292755c38d29193a562ac81b09d2306c43ff89050eed3a06252858c9cff01ec99d4e798f8606fa73ac04d0546084245ac0350b8617a404b88b50f921f1c963930107c614340954e73824e4daa736c5c3271a1d447fb4e69888a5582724c5bf27f92c5e304823695fb111c2444a4d808217441f1492b80ea1824a344873834e06a4439421d85fe07ca04ac095043a392221cc4391e2610a477d44398836108477f421d9cf2559c10e932f012508760508ed70a7e151449580931e2e01dc03984ff043a3b4c7658e91087213ac58b44399e06510421a8ece843b24ac04980771dae087403b84388133174404c492baace4cba04cc04101311ee602085d125f510e62a4853f00e2122a1b9c021265108762ea837d06e6197436585f90c921ae410e8473044a0b2a10ec5490a7e293435c409987c24afc97d409592563b3c76b87b901323b2c10e8439079a02540498e69289e3b6c2fc8ee70a9214fc49a8a4d821a120a04aced70f720264765821d00c20f340d48e6d01ca4cbc14382a302263a8c04a87c925fa4e7c97d492b9dae1ee404c8ecb043a018421c83cd03521fa47638e73006a3b2c0308f17226e02523f4c4492699087620b841f149902663dc8ed7013210dc2188ecf1d0a3b1a04cc7e900fa39d41ea87b92abe02047488eab00be075404383cd034a087478b8e69013200bc05c931f0f923b6c23581350822102458b8aa11256423210ec7e906e60f543dc955f06fa01f41658eab00be10e42fe8ed7079a39b404b87c72502087476d865d0d961ae23f4c3d50f72557c755805f08720f3476b81a70352024c0158e6d2756076c7638ea30ba210c404b87c925fa3a5497d47b98022024c0278ec708620044049804b1d020134751804f1d8e0f343dc8ec288733b5c21c87e9082e4ffc73f47e98fd23b4a439c1db009a00aa3f4c43910e61fa457e8ed71d8e3b3c2ed945695fb10e41e68ed703522bf400880591ce74cbc0728113050e0a8c7394afd95fa21cc1ea8439079a3aac02f8eaf00964c5c7404eaf879a069c0d4932f0056039408981db050e39ce98c8ea295fb21cc21c87e915fa11ac7674afd87aa557c026808706fa0dcc57e82d104d6510a57ec3f925a51fa621c88731d6e1fa4027804b079a3b1c7408afd1cea016c98b4afd824e0f3423e8edb0bca1b049c288bf25fa3abc07147e990e60f54aaf8eb708720f340d480e5265e0a1c0898afd0fd220443e6809500be016c0938e7295fb3b5c0d48afc9d6f10e47368ed690e721cc21c4eb3a6f2401a439c3cd1dae06a4765806110e639b404a87c9258e4bf475780e5009e012c7638e811ff63b7a757c3cd1dae0a1c15187e91d4539b60d48e6c90e701840d4811310e600b406f4873822606a406f81130bd20f340268ea301c60a1c43987e89d2b0a1c0724e6d805a00cc57ecea30546039221cc4391d96024c02c8f17079a3b4c21385e9262217a421393752ab639b249ac65d0d9a1ae221cc4390126020c57e807d00220f3476b846b1d0a24d47554e85887a4d3249acedb126a024c02c8f17043a206c3e680951cff3b4c2198ec6843b17c410e82b71ce92bf6049807d010601641e6843908d6516c76d8ec71d5639d47698e6908664c7a21cc373012601f41be808305960f3476b8eab1cea3b4c7348ecf0bd600bc21c944727ce3b6c3e6865d0c06231476f85c10c3a1aec35c45c9a5821dda1e6ced70b920f3472445c98b923b4c1278ec28b9308ec1b585370baa39fc2e4865d0d964c4c3ad8afc8b933b6c1e6823b0b9229c472480931d0a020c7658e95082e30cc36c95429d2b17bc1e6823b0b9229c47248e69005e024c02c8f17287d39fe73f83cd047617245388e49012601fc7424e7f9cfe0f3472485ff1d0939fe11d85d50b9229c40498021079a39240ed837d06e60de42a283371d0a01ec11982d10cba39fa742ceab04863b0a73fc6fb0b7529c60268a708b930f3472485c91d4537be7558ea3047e39222d4c5a90d252bf63c0868e8017002c0ba4a718bba0a8c10643cd833e0684ab29567047614fc2a283cd15fa113422384ff14e23b2c74885450a6e13640d481a700ea077401584eb14e63a042668ec694e314fc2a284ff06e60de41998e9114e20c5c76584eb0142069c0d489f313ea00aa538c5450a6e13640d381a91cfe3adc5388eb295fb08ecab383cd1cf23f0405a807100ee3aac748853f0a8a13fc1bc837306660df418b82cb1d9639d4275954515f90f366f783cd1f8201d40968092879b3abc1e68e79825a02740494def9d0a3a540d3853f0a6e15140d4844d088e136477584ff1dde29c626684eb14e629c4050802a879b3a5403481d51d0a14fc2a280b500e201dc73c84ff1dde13ac2fb8def28824ffc7798e6d08420f326f7ce850a6e151426c8eeb099a106c6f75565aaca559e00880430125559676995651d560914761556580ea024c096932ea933114405a5361834e06a4a4c41b9834e06a42d985b5005506de0db81b926c150662e782ff2831558e1be836b0352037c071804d0551558609780430169557e0d381a903ba020c015555d8552038a98cc5d10082) (q (ReplayFast.packedGroup 6 0x436426e55f58e3a571aaf9c04f09b157c6294878aabdf1c543b055e78332068aad6c1132b7951d666381ce990f190c3b34b5b880a1212468c189081a140a403c8d1100e0e341d48c8705c20f141db885910b649c493687f72b722d6c2b78cbfa58251d40de4c8791a2201c08981cf07520e341e2885b0fee21649368c871ff6331c65f417b82ba0b8c0bd55a990b60f12ad2c1e12b1155f61a289f891a30ea41c683c510b6234440354a78752579a400d4f310025562663c1851df5234647d87f70ab23a543bb80cb0cd250d2403c8d1294e201cad28d1a900f23443b7846710b61fdc42c926d074a1e7ca5395a90d46201c3c48c870e2a1d8466354a7875237de1c68c67878a216cad6838d07520f1442d88fb0fee0e6c1bb94a691a337dc468838d07520f1442d87f718ce201e1d4838d078a2164938957310b61fdc5ad838d07520f1442c926d05c20ee4763818304260cdc38a878b0ac6071c074880691a31aec1c6957d07522342abed57d1bed57b62468120abd71db413e8382ab5f0e6c101830aaafb0e94ad755738ade55ca6fbcdf72af957a634d86e2abcf23e448295df9e26218aaebc38d2b6d51a631e87629bef4bdc6fb9468aaf306044775469aaf21aec1c688d09bef119c42d87f7071a51a46fb80e90736578c186830f06de078c0738d9108ce217c410885b0fee21649368ffb189a3a541a28215022a09426fbd5790d760e346fb88d1878a15641cd828710b6575c3fb88fb1d2a4a143bb80bb0b8e23426fbc38d08ce216c3fb946908ce217c410885924da0e6c08995df2bc6573c186830f06de078caf38d911ff6313410a8df6abcf039c0c281a32bcb01c405a4df79bee31341a2808f04a1578e0fb830eabbf119c42c9579288e577c31e87630e2a3644ae38c3aabbf1dbc3ce95de998f1dbc3d18cc72bc30d1c8ca5565ab764a2aa53d4a72ac9577eadf9194abbb068418755db8c621d9aa81c203061d201ea818cae823f047c4034cbfa9a232fa5add4d116b5319ea688c66990f5344643417b82f652caad5c10b2b5557661df92730379571e41e882d042a0d14ae348d18cae1ebc4688678abaf216c42c913705ae2132aeac361056a0c8a9f1c3b1037d043608693e2aba7069c171928cab9715641cc95cb035d574623e847308a1573e1008159061d573607783b12ac1572e9549284ab9320ac3fd557daaf20e34abe55bfab9256fc62b55c986a20d146d355c7a93e0d8415c55c589aa0c32abed57d078956be170838d2b5d570e1e2913710b5540e1d2846704de540c42c4cc79a3a331c2ac9262aac75084ab155c1a4e606eaadfc347182556f6adc81ceab774a641e255b983063beaadbd273078955b6320956cab6b216c1ac55b3861e4c7c26e55b1830a073aad7c3c510b656b61cd9136ab57041c01555a9a9a23312ad3c6430ec55696a608c66ab475594ad0c377226d5596ab282acab3f0b8489b559d842a0d148a0559b86ee0da41be93b8ab330ddc1b4830aab2f054c015553b87ae54eaacac2e50df5564e185830d2b230144106558f8ce632baac6c7772abf557c482558b88be199aab1c27907364ab416894350552077405f807b2ac607dc1009427251a16b4ac4c2e30055561e2a08480ab030b34ac082d0ab0b013c22d53b9a5424ee41c15583874e0e8c5c45579874a55e2ac0c07b046d55fe94c8358aafb216c3fb94d1195d55ee80a845aaaf30e8c66f557785ca0e0aabac3d307aa1142ab9c0ef037d55c61728310a91b523418853d187ae4f42ab7c04f20291bd637a85ba850b0314142556d844655ae0598268aad312ec26b55678746208aab2c0cb1d2955862b681beaabf1f041e2555b87720e0a761c1f71d860c22a23c641288d55160b695438ada06f2a98c14509b954360ae84dc83ff07fc13554eb8e2a1d8aa68c5590d9d532e1708183066d5306948855925521b3aa52c5590eed524e2dd872f045e0cd2a46c377055d521e18282aea8e719cc8e55469828a4a2aa2dc1e305251cbe395872f0b75515e4168858a8a31aac35785ba96330b8458c544f89421b9aa23c0b3287f07dc135542b8aea121aa10c39b04064dee13c82a88d63101428146ad8d5a1ac42dd46c787661b1a20cc41926f522d620e88b49cdb10ec736492b84b224aa9fec38d2981110e02f84428ca310943284869885e21a29aec41d26b94f9e1d994ca9c931794724421d8b9e08729e0c4c12a194eae05195308453027c114539f873652929cec43b278107be01e81eea71b01aca154b3981062ce2412c1d910490b7e0ec82de8f8b07643e2427783ae09da3d7c1d70f5d1e9e0eb87a690a30f3c428484f879e213a22ec3cf08b920d61e78834906f0f3c41b52c18ade4b027fdc3af1ff54e161ce877e9d2b0e6474a4e6980ee39a29bcc04128a124d63008934a6e301b49b853758aaa53429b5c5fd27394cbe218938c9df715e477d4e758bba39d2994c3d52abd4c7e02a9420a633097ca394489889a122247ac08311e9409602a9024a62f0ed4938926d0ade4b040de871502c61402989d0d927fe0a9a988c58b095d4b4e48287c108cd4b061da878aa26f0e642ac87f729d606ba850c39d2899423611193449ff715aca434f4787120efa78bc5570d9d3c4e2b7927124da06f4781c31b0f153bee1dd810f038d3bce0cb88fc9ddf0dc41b282a89dd7) (ReplayFast.packedGroup 6 0x5bd61a59194a5674acc18156f3804a005c06f56f187b20f4c26b4e35809a012c18447138e3a1c9471a460d881e1832387d5c910b1164e38985930e1d5bbe1c48290ad273f3cb499016addb18fc3b356eb80a60c22b74c39d2dcf0c34028830a9f773f2c18b8fbaadcb15bc1da81bcadc70e748ba4f13876a3c4ab70c1a1061955661da9558adbf32fc42c56dda5323d1ab6dd5770b755b661d183beadaf176418756d58e2a1ac2b69c4052c3315d4b0c56cf821e5b3ab68c69b01d20b3ab67c6b3059d53dea7b82cead9b1e7c8ca56cba4fa1e32b64c27f29dd5b1e0ef81dd059959960869664ad8b1ef436256c3a31a43fc1468fcea9c7043416594ef29c55b06b4b878ca71f1db49c746058d6a1adc2dd418d83260634015407f821e3bec302807f059559961679521045a00aa18ec3af0ade4b0418e81bcaaef1dacabb545d80960134187460585a20b2c3028236818b0314a2e4f3dacca3cf408a81191fa9513e320944ead7f13042a556bda4ca5aee1c483c4ad73084c19956b783b6078418554a1890e121422f94a0ac370ee4b0d56b594ba298401556b3ad4a35e2b58d2651ff532fe2b783b524e249b465f56af8e2a141aaadc2e12ab50d8eab9880906c55ab618585dd2b255aae131826b00ea4b62b54cfcf0eaa3f6aae4d26d25810a56ae48294ad4f5a7c3bb55f982b257e2b52c3a9078947361d5926d107a473442656a38c7a1d9ab50d28925095a7e294878cacab5954147569d8aee065c0e3569b8c0e1ce2b4cc6090e715a5e3df8910ac9b18fc374545f849645227b1c0d32c99031e2a380c708be517a7adc4a12c113d367ad8f4d04963d8a1e4c3c902454d069a0801126615a36b4694b1a20e52c47b9568dad1a091c12690ec8eb3133c3ac48c191962302b2ac1e32ca95a562bc9294a9b3061ca6c5693822a3daab48c1a104c15a3e7bd9151047e4442b46cf4f04823d62b45d01528c2013c153568987365a1e346877ea6b31c540b19358ac8717ecb218738ad0b1a2c3bf4b178a0601d458b56838d3653cab40c71b1ccd59fe1cc928aacfb101c242567b897e1ca4aca5679a9ae59deac585baaceb067c85d5357876a15bc9ab94f2ac4f0ed4b13567385c20cca748c3990ab23a42b38c0df054d59be170939eacdb067c1304fb3ab5645ca79ecf3d1f66046c80e566b8dba59a63688484accf392c762824f1da9599679e8f35022e3dc2b31c547091559867628ead0486392a96fd2df26820ab2b2fc1632c7d5976202965b8aea1202b2cc377054d5816b028f68ab0f15d4ac356578c1201ec11a5655828a0c22b29c5fb0e71534e1cc928b0ffe534ab28c071016a004c088564f898a152ab26ce9507920472b25c4cf11ed59262b683b51ff605b49ab5647876258a2b22c3b32955590e2d18646ac830c141c1563f828a068a0c0c5792b56071c2438181259958f68af8f69049243f2128c2511b7d58863079620ac77190c133560d81965832b1cc7150f1d58de0778e66ac4f09e416592ad01d21a6cb139558ac6b01d411b56338bf21ae2b18c7f7035958be20b861eac5b1dac2dd562b84d6098c03a933aac531a8cab99627a4de53cab12c4cf0ee9588e26591daac4319a4364561f8ad64f9ab0ec27925af0eec96b561b8e62065c19b5615a96a5852b0cd33309fd585ea8092cf046201fc2815615a59e53e424256059eae09047d455fd85c256bc947876b2c2957d615c83610641558e9928710a9bb216c233431186ee0c42403c38d0ee919ee42c835884a3094440383a9071619ea96bc6b325ad19ee1e2867b10b5516e38a92c08cf71fdca2d425184a2201c1ce87690cf64a3c29b94dd012919ee1c583a902260f1442c926d1b223feca3a8e0e84a309440fb9563061d094640382512be257d41c5839d05c20c2c3b483a9078a216442d92710fee341cab9867b0cd20a6c04a838307722eaa33dc39d05c20c340a2867aabeb364461d8d07068a085470b91410d4652d48c755f18d161e449c2425184a2558e0ae81450716558caeac5571c0d558e1d49604a843216c946c7f7035d49760cd8efa8cf70e7433d467f819606aa33dc7850a9a06ba128c807073a531412845918cfe164433d4251abc6094440381132b7e585caa88279073a1da43459421055250d40ed8201039e0eec94682e52ac6037c01386ac84a3201c128839d03ee0c2416b8d912bfa341c1ac885907520e2c41e926d1c32213438e91cdabaa1e22128d5f51b2256fc1ac885b0fee2164936927107524734ab98250a39b0ea468e871d071657c2128c38b061e078cadf835910b249b47fd885f1042216c3fb83a92c3208541298251011e41648a092c5296a5404118807f230e473492e90aaac33315c38e95f1abe206c2afad5bf100e57d4b0bc7a1232957d6adf80cb0d1658346c88d0706b2078c42f88212bea045461d821504a157d642c83a9187657d470c561585c24a3c1db876d2925584e2ba88f4ac230574187560f8c021d02b06c39b2919582e0fb82aaac1318f422c560787160e942ab9605ab7606ba403c8071c35580e140958aab0f561c27f5601880a114aaffc56d24ed57f61a38e18abf307f4187545b871657f43fb95f910520e7465780d328b557f60a2815d035e06ac2ab80d3196d57e62af95f8a8b71e14187866928b557ee1118ec6abf3381c78b8caeabef))) (q (ReplayFast.packedGroup 6 0x96c06f802305da1bdc3b14a93aeaa538a512c10f02ed27ee14781772c3a5d5a4efc9df144a2a4c4fd92a7067e56d2badcee925415d5e3cf817707760a3c13c810f25a20b2c77d86b5033e5d5c9bd975984d618e4347575784b61d9abaac76b05d60e0a477c3bb1df6043c165822511dd5d4e2db802905d95d46011801501bd5d3e938926d10015d36b4b81aaae7b12bc2414d1f870e287a370c38b078905de97b8c3b0dc2347c1288dbf1aa65cf40bb8d0694470b645114177870e0f1442c8d911c320b6419f8a2282e705dc0028172ad3b101422c4d1f9a0e347c37082511aa60ecc1dc81a5072236fc1e2885910b649b43fb97091c32381cb2285791c1e5a740cb8d638ed2157c25c93df09fd347e37082511ac6334468e8cef1a3e5b361c59457a5364a2450f4d6384a2354c6df838b07660f1442d88fb1c324a6c70d46e18dc2341a68cd28b028a49e2370c6e12e7a36fc68c94570f22358c2bb8251030a354c1c583c510b61fdc42c97091b22381c16c833f2d9a4dcaa2bd4570f3d5b3638a91cca8af18fc128838b078a216442d8d530716386c6c896ff05b253ac8e64d199b7e1b84b9e828f28ae0e7cba082511a31539e3fb9708a8af36fc37096ed2e7a09441c583c510b249b4a2b8d690d4657bc3c4545787160f1442c926d28ae0cfcb665457abde539a954d70925524dd29e6c3c51c6f4a64b8446e19a0e1b841dc8251076638dc3c88dbf1ac615dcb4e81970e621384074937304264f346b4838b0d460f14a2b82baa79b0e1c1e2885910b620b43fb82bb0d465c247144d63876609449e68d691ac60e2c933961ea79b0ecc1c383c510b249b470b961f1c1d38de14783b30dc20e7c12897411b7e34666a98387078a216c3fb89c5ae12381a417c18322e51b861dc828f04a21b843cf863f2e8e20bc68f8cd1138a33bc1d4818311824d9468c8e37066d4d961cc974c9a331c54398878b0ad63462417c79f076620ba71bc2e71f6523060fc80a904d520be31f8251030623044178d6d1bba0e441e2885910b649b43fb878d0f125c242b1856b0e2a38b49b98e36905f060c18a8251279a20bc233885924da53ac3c4482f877234e49b296ff2d3a1384417937181d24dc29e6c3990e8606d4855918b1b7e119c42c885b24da1fdc47d878d0f124a2c942856b0bce04dc376872702e5230635386a51c3623041288dbf08ce216cb7f8d52918318fc3a1828f23161aec1438559073236fc233885b11f64a143bb85c70c36230433c53659a723744b7f856b27991b8614786e126c95d3648589132e935bfc4315743872246549b396a48dc318fc0c1974707721b845309742ae8f076c0ee82628dc31ba423986e0ae871a0c344872f0ec911ce2399172ae5f1cc43b2536587720c54128818326ca347c6688cef07225cba9b3d6ff10b54d960da82512d9a42ecba186a3239e45cc074847d08e646bc8dd806b09264d9415d8831121e587c1fe936702ed5d0e6b48e3d1bb25bfca6e57418abe1e02959c14f25655cee02180dead3f167c35c552985ce0cdaa12c8f90fea0e4494582f725094dc610982ba94471c748e6428f851e32ba50fc3a9111f0d341e1428f82260a3c0e7483f867e0d1c6b5452b869a369a147cdbf072a5d1c1d483c510b249b4ba18251051e5094695428fae8e36fcba183a907763bec0878cc702c60e541e2885b0fee5cec36783610a560a3c41f833f1b2120fe1ca82132a523642279d27124da5564a7980e92e910c9e05981a2864b5ac41e2428f872a5d0c14783a92e8209b416a869b078a0ea442c885b24da1fdcb4f86ce851f034c1ca82b3143e288c6bc8dd105b20ebc392856b107e0c94193828f04da09c416a869b0f1e242c48687f7111e06ac279814702964dc2147c0d3051d20fe41f88412e762434136974bae921e3aba3c1132e8e073aba4c69b05a95d1eadc9742ae5b0bf47ed4321907a2134190826d04260b2a147d72d051d5d162fe85baae8732bc6839701076636fc1379741ae765cfe42d96baae77034cb9d48338086012c0d1428f81a60e540d582f905e620cc147572d871e5cb2b9ec3b3075e337ab9dc3950fee20a441381ab2e730bd414753cf84464a8a9b8c06d279e4dc2b9bc64304d15cd6767837721190afe1db82beae671c549a957318fee216cb5256ff87325bfa161c2e72119031616180c4ae5f5a9442d87f711f64a2c94282fd2d995cb63fa87fb109a20ac1b082f1051d5cae0a3814b0f6d5c7e2ee971eae5308b4165572786520b2ab92c2e707055c8e2ec820eae4349c4aac571f808e083ab8eccbf11f24a6a15fd27124da32fc1bb880085770afc1af82baae371cc40c584e12886140ab8cc5d905555c5e35f8776ae2b062cb89c57526e55c462eb84dcae1f0efc944929aae1b4a2c88f970b85fe4a12b84c3910aae053c0d754e58ab2053ca7256cf9df64b6cb67570790b65b62b82c4b92e094a9e1cc85590fee23ec9534801876a2002b82c7150a0155161d69544ae0723e448052a79d2a4a9c3bb570184a2354aa4ac01b0022037aa42c559292a5212a12ccc71ff6358a03fc3bb00fd20ee2fd87408ff30154a1243018ff220ec18054e79b4a0ecca7356ff8fee23ec94596fd85fa4a12402c16d0ada0c9440281bcadf7079488f56f9871a5a86b5083beadef5bdc695834b1af15bde1a083451a71) (q (ReplayFast.packedGroup 6 0x176c33480952c9e4052bfcd7f90af61e741ce873f00fa0f5499880932ff7073c0e297c925425f12bfcc1590af65f240e7564f880a1284b2757d18a625652b27c0150c7a1e4422d85db0ac2593c1b6839b2fa2152ab27c7912c9d5fde3439014ac9f005402980550ac20c241bd82e52c9d5fd61c5953eafe74ce427e57f183b6077413357ef81a62682be9c1db2fa55fb60fe826aafd70fcc00b85baafd338d407257e7aa8a28720abc2e302ad5f962d385b50d2d50c6171943097e3167c5f857e39b8614446de57e187165f7e1d383c4afbb436426b57db802600440884aad95662afc2338aacafb30574be457d7828a496a51ad7d70a36145c51a57d79486145453c57d59afe55146eb55978716497e92f83c48097012cacb57d383ba09829dbd3b7090156261cd829b04025622ab7c5db2add5f4634b85b10989015e0ac8056af9f5cecbe6d3a503455f2e03b804701695796a30830ea963011caf24f4da962093c1228f4caf93070c0d157c582b25f12be3c491156d5f160a995aaaf8702cc22a548d8736013c029948c92e3080c75b491b92da246c4b8926312f95f061c581b0a2935f048a09149049e3d62be0d7c11ee609147b557c1848e090c8c55791af22375428b8dc6af7f498c64f4311a66a0aac154804b06215ef627a93deaf77061427f4fbb9f763f3a03cc07900f659cabd2c6412f4a09aabdcc55117615ede2a88806af6b15446e257b3892237b2bd8d2a12b1356241c157af90ae15fa59bcb1d1666146c58a4b2d8af62cdc288851716595eb6594851716415eae2998480af532f3c28b8bbaaabf0e34aaf8806915346e47b89147236246243a688a8af4f3aac1c68822af4b518422d57a3a56a116abd0c569074e39e2bcfc56924ed2f8e5f18dcd0a2a36dabcecb41068a2d82bcdd555037d5e665eb834506a2322aa4fc49119e92f8e28d85171b5d2f6e1d5949e97af2f5c5ed851917c55e5e2a8854f1c195e565e7851b17495e4e1d381bf0cf749c433d57918a2214246e6578f974e145c5d7578d8a82122abc5c389071a2b32400d26d24e209e41db8800af135c249c89544803b00740088160af0f121c2a584bb0c0949f61d4927d29555e162af877cad8b5b1448754a5829e0c04b844a9387321fdc47d8e95294a032c54957838e0a4dc2bc0c4b9262d5dd6111810505954a9695287769b4f0b64b9e4d5b9ab6369c6b64d5b8e06356a96bd2d72eea16eab3ac3172ce95dfe1c39276adef5bdc6098c03067e308abbec6c323755dee10785dd0efd5de60219330aeaf023cbab46f5a52a1bd42a5577786960d3c6ed577586e6009c088577383ca43fabb8c26304c202cc322576f85f60be4832576d9f963cd41238fd6aed707f40548260900b0b641d68804a9030e44a40576983ca308aa40c55729015c062af84d6858705f41614177ae0246540bb834b1b7d5d9e1d9856f2ae703bc7734cc5876655ca62acc5503ca33126adc7011ab55d9615b915086070e1c181576390b25aeabb0c575262d5d7e2088084aebb0e1c1e2575b871a1ddabacc729097e13f2babcf7308463dbaba9c4c102860dec2a5530b8c0e4c2aba1c54302855cf6137838f104d5c3e38491fca6b30edc11183b50ade42349ac8334ab1f386cac78e16ae170d34b87552785b20e8cb6c952706455b2e1cf8780ad7349ccb6c56b3873e0e0ab16d6ff100505060a0854aa5175c2c94555fb83f60aaaa71c1fb04c5502e31f8268a71f1774347537187224accb8452d7804a007c088436186c20b5cb5c82b89ba34dc419c4da78e0a38b2549c66905552896953885a85db1be426082ec93f70cfcb6c417782ee30ea41fc71d0e1d05de0bb92f68a5714ac69c883f1a5514ae4fd883f0a5527ee6ed83431af1277e11183b72c4d2716297940a91df088c1db92ac86430ea4b65428f89861bea0bbc177051e09e496b83208e274d943c644df8bca39b2190c32102ee0a3c26f839f021e09e4767879f0776039c389873b15250c860bb828f13be137c1cf83bb04f20c844fd81f92b722894165822704b627142db94ef11dd27ee147817709be0c841cf83bb05562894968865d1df6067cbac4321873e0d9c14f95fb0641277e1dd810f03290c863cf810f064127163cf80e70e821d92190c27907760b2c08985791df6058c0cf80e7033609ac32188f50e26271406f8279059623d41288113009e12bc99988eb09b2354c16c8320938b030cb9e471384a234ac6bc97431b51137e0bb828f2c3a06940bb83bb051e09e44e2876907060b5c26f82510f421dfc34695b92ea6043c96882cb014e1bdc77d878102c6157c07391d306421c4c69549c582ee0a3c13c92d702ee0eec14789c526f6043c968865d1df6067c13585d50d1d2716128828f02ee137c3ce81a507765d6cadc89df04f207ec51292d10596089c12d89c50776181437b80e713f62a4e38991d293f7406c6d349c5877606949c7962d0705137e0bb83bb034a0a3c13c825113f61da41c192a109be4a7c15386850d1a07e4adc9753021e4b441658a932641137e12881a5077609e43b48383022656e4ba982d72542043c165822729c61a143468e750b761be437b8efb02c6067c073819b04d61d84321877927fe137c6a98321872227143fa87f724da216cb5983af06423fec19f8dd0a9c709e41dd82cb034a1da41c1937b03f2) (ReplayFast.packedGroup 6 0x1e74b71855f0d9a121c2a094b6843f001c10f95710d9a15e436d848708be121436b82390f221a5c2ee87632f324f748b942398af6001c10f95710d9a15e436d84870a8254ec242879d165a077430580830472547c9ee9594965b001c10f95710dae09a48a497c7165955c636685790db6121c22f953b0dae59f422d85db2ae21a5abfbc45b2ae30e74bfb9461002e014cab8951eaf570e540d75501a8c2600a79ac38b2591087e79a8553043e18fc13581fd04d25f4c0039501091a1b54bd587630e2a4ce48b983a12f2d608ebd78910af2f159cb67cedb0afd540679a821f0c7e09a40ff88b30af2001c37194090d565d5c24183d726421d8c172933922e60d941d0830d028a038c79e90f5160e145458550f587162f561e290f510b522ce25084591f8a1b8ca0486ab264222cc96744df8ace535210fcf350f22087c25086dd0daa123400386bb09be2ab4b67876291530e2c4544aad91fa1d8a417c3b9105d23f696d88fd2a01137e071980f2f2e0b3c8a485670afe2294456926d0f822ab43b184df0e2a034ca6a8bd4b03b600460c4beba9aa1e2c60583ab17d5087e79a8791000e6074c1186e328121a6c357819322921d0c10f58238af21d6c3689823090e12141b2854122e602049a988f2b04f11842415825a3123dc48a391b90bea46da10fd7972f8e40748d891b31ee2451c8b4843b0b7e016c1d7821eb04718c436895932a760b9455c581d9e6a001c31e845b263e600e1879799033645cabccc36f06ca0c2a0c9d4b5046a0ee40c99172a91b0b94a284f35a91a3cd436e826b03fa5f4c36a84a1000e15ec3ce97992f5715e4a9d8efb07765484abc579984d215e4bab969309155d5e9678ef311e95a4e1ce85330f09523679a86dd09421234596c0070aa6038ca4695b90776039c5f18b2d0ace0ea42bf88ad0f825a4cb5d9798a91b038c2a98be3166e5a4ca46914906a2510cbab8cff2ab7498c653548d93022f5a79ac0070af6523479a86d10d661abc355826903fe1e745ee853111d60f54041932104724ce4aca548d9e6a1acc36880070af61e741ce878511d6038ca218f3d30393cd62bc8007090e14cc2bd97aa93030e5448ec56711530ea496440078aa6001c36888a9287e24248a486cd073624a423e86d50d3615ec0e781070216116448e97c52b9e523248ec91d130a1244c0d898092df518475b492983b625ba188c39b062122a645480070daa1b4423e8459302122ce3958762915315ec0e788a90f22001c23f847d0d661b5436884590aa622cc79a89291262600a454c57b039e15ec3ce839d0e7e001c062847d0daa1b440d281c52ab655dc805890704d20bbc22c88a8b0370ea48b455f7abee3ada58ec07b1639605e29e8547090160460ae95f7061d60261b29592aff709a403d9808800f15ec00381ceab030ddc1709580afb30e6464e4007afb2001aba1c1db03be0a9aac4d3350f39055e25e8156aab70694aad53358d165b8a003c57b000e073a48dd2952cce246a003d3350f22001c1cd857b2b121b6c2b08311020e15e40d2839b03b6080406f82ad06fe4a54c015589838607142bc800707364f44bfd86e32b12600c0ef96f3054d56262bc93d10216041c0d281db04025624ad598172b4a5d0abfdc6d71d6e076cc01548dab4a0c3299ac57b039e15ec39f8007073606940e292a10386042c2bc879d0d165f24bfd81591ce6605c2db85a50b5a54bc99a960b0dba509c39b91492036264a4b7c1df055111c62a78dba800f001c3c8948d3022123423886dd08da408c459c7430af615840d2980f2f2e5f24459823b2fa65f1494a891b9d9a392c76a981b1d9122ce0e181c50216043c0748b1d2292246cbe2891d116625bac10c38d2d49604600398110f22608481148a991524524be35821afca605cbe4581f8bba1a5ac08d48d000e1e44bcb86e30c7e1894318857b039e603c087810b2f9208d40ac9817041a24a479a9810925324a428a8932b03701849ae580984d21b8c5f892d89573189431886d72b2607841bb9676800f60542bd8ab9039e0714085810f034a0e743b480070dba09a4c0485ad0b664b641429322b013073c0d297faa8631304a1857bf874a5aea3f7c7ef02e13f661c496a49e6b1244a4f97bf1b591f2628d8c9e89bf3f5c7ec8fd11e6a137c7ed40079572602411d948d2f5a603cc098f711faa46640178431000e1f249639377236d2ae6a46981b0dba12342bd8553039e043c08581c5038603a458e8ab8b03b452455b4b1da9f24fe4a254ab9a2922f5c4598b1d1571606ec0a839d0ed215ec0e781a50af24f44bfd5819831659cac0bc57927a25f12c0ac57b0f396046882980b3021604e2488de30a2e37aac08d19923123dc48db843128dd5f1ebe38c28b01f43643d5830eb01b4bcc371580ba3123dc41219146b013517499f58078bb20c2abfcc5d707e9375638e87251ba92e161d49807170a06fc938880910b22444b5d97f919052e165c2871d1771601e73394d52d7a2d62c02d2732d75600ebe297c8b0030ea4aaf57fd873a518418557f9a9063fec712548daff23d6cbfe4bc180aa52325d9cbc10a22145c5d94bc1977214245e057ff85c60662bfed7f9094211642bd97f909421b5c5e997ab8f3a2f761ce878497a714bcbd54b3f97a62f74b248b3eaff311ec23b84a10af65fe431e845b0dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x183436b8bf12fca1ec40828101046a452407e8669012a15ec51d8ab9170a11ec23b84152c9e5e8a5c2c45930592ae60ae95332c2213740be8812947745245c294ed2c225e8cc1647b1890a27149c08135296e55bc3d8845b082a28c600d801101c91ec6242877928ba4b32306c0c7000e12a4371875b0c6218943068105020208d451882e130121ec2518c0c7000e12a437186250c1a0414080823501fa07243ad86310c7a28ec27185752cf64f4455c83692b165fac2dd9825130e60a42148a30947723cc4c19303305a2e14a17830f02a628ea5fac50f0a2a29ca51dd829301610a4519802b147627acb24894e970b00540ac95e693070574765867b965a1202306c4a90dc61d6c3188625090a4e0409a83d517ea5654a2e836901ca562c01285ba8a93077498a4239a7e206c2063c57b0f3a001c2549831018e0b8411c810101fa15242ba818b0ef2561c20293d10346056451a802a8a93001c2bd879d3062031c1708239039203a42bd879d073a0c340a29791176655649c8925a84730e7425481351c6a1524072898304711526ac4868b0dc508e64e29757090a0f541ce86e32d5a08e447a8268850b19ecaac40c7800e15ec3ce98313066072425482850dae031c31497d32f4a1834074810101fa049c96c960b2ed615244b8c57527a200ac3bcc153286115265f18bb32ab249c442c83b50ace2e14b5d85090a2a328a063c2850dae60c4003857b0f3a60cc1ce84a9018e56244b8892901d2040409394f905560ab4a30820106ee09f42a4862708a60f54202932d0b761cec14745498aa607242bd879d1f8a2f8cc168bb32f425564938885930520d64775842906a23622063c2850dae001c0e4857b0f3a60c4c1983bd073a12a43bc857527a23f14202965d0c4e18ccb34854912de031a7e2c57527a2544c1ce860d01fa2f745e985fd0c965b5cc0381592b491de614286d73062001c2a981c90af61e74c19839d09521de4313863317ba564c29793d112dd1de62b3980f0c1a03a4a7c8be3305a2eccbd09829170a10a428b85091bf518364e28bdc850b001c0e4857b0f3a60c4c1983bd073a1cfc25486e30cd21a0434580950c1a09a4afc92cf090a040407e828525b216b4bd8460d8af61e741ce800709521b8cb5b86870d161a0439f959305ca1de42ba961727a252842dd80e90c1a1c54733978e8ef30e7400384a90dc61a1c345959305ca0b8c33480950ef21314c1784591f8a4f7c11c582fb06a53e4c175835890a4b3cc175833873a12a408282cf090a271409a94f703ba0f543c286d70d1608e4afc88f501ca008c9665831800e15ec3ce84a902ba157c26e84db097a4e0408080fd10260c3ac15cf71047e451ac14cf6d2286090c8c258038a7a120aad0c7f71d2a032c1cd95a105595fde66a964919d95f7647a8484a7c703bc9f14bf397e659245f4578dafa6192a966c3d528561044966558987361b7436b966b270224a41ea85fd2b125e343ce55898c621d6cac457c78a7a151c243578d8dba1b444e297578dae2f72b34c4a12cd21162b3cc0cb035959de2ba84fe955b518455655f78a725e32ae2c081082954ee30585baa91b373c2848dd6a36b0e9cb5d496f83c225ba5fac63f0eb6565455c4aada02a168c3b1830b05c21d024c1c461285525be1bb82e52ced0c4696d84fc800f001c8114239acfa5fda10fc2830ccd064e1cd89291d6e0c34101948c800f08e410f86cd0daa1b44003896f0622064c3b18eb7305223ac99997dc8327001c10f823912de0c441cd86cd12521abc35986d50da215e4a1f819322922ab4241980f07ae55c44c14aad84721b4400386b30d5e087ca1f8193229225bc188839b0d9a24a41ea8eb70406260ea28967b30590c461cd86cd12521b543688579034a3d6c22d8fc508ea3adc10194510ed60b9418684d528c20c424b7c2390da2001c35986af043e50fc0c9914912de1acc36a86d10d36154cbe3934317ea30941d2916892df08e410f839b0d9a24a436a86d10af2069422d84591f8a11d44b783e728a21dac17295c492df08e4368821f0d9a1b544b7845a9167260c28a898a8473001c10f823911662ab4c0186db02ba57da556c21f000e15e411c9679287e5874459953b0736603c8da86db125255c4bab848b0a8260ac556982fa29260b2c15d67b09fa1cb4a805757843e08e400385792cf222ccc07943f236a1b6cab8839b12525874a9d9757229260acc16d82d18561424616582d8a2a143c621582bacf6103ca8051b5ac3a1214bab91492f8e40748d88f71228e46d421d82b717d959e6a9d839b0dba1894318875b0dae121c49485412b135654a804bc197820fc2ab8c2030bc154062dd827d2cf122ce2bc84a10c7a121c22d95712a0108e610f857b2b1208e2045c08b187d08e60038579043e15ec3ce88b304721a2c371848d0aa62f8cb49c567115122ce34586dd2d26121a11cc0070af2087c2bd84a1090e14cc3ce868b17b9087e11c821f000e22ccc1586d10daa1d8cc1488eb266652dac15c21f116608e42bc800730061b743b198292ae2122ac14d3dd2a6560562cf8414b00715e4243957182ba2cb2459c0070af2087c11c98152dc6157c36d86cd090e1504a3c8b2c8473087c2bc80070af6128411c863d08b60f9c0ae8b2d090e1b34187931f116609a2596c5410a66136a11cc4a10af2) (q (ReplayFast.packedGroup 6 0x44a451a843128223d5a62ad3852f0a11ec3be855d1b8237a461e8c550696355262ad431281a315428a8d5ca863446c8898d698996382262acc551ad150360f28c550a2a32e2a03c36506ce4f7447a83329f0b3df42658f849c6f38dc1df53fb8c62387a9ded16d0836459a9dbc41b1edd436e2b4857f21b64b02992c4291bd1335666a8f90a62b159c2bf5305a62e1fd2966d2cd1eae08f47c352cdac7a3e4447a841b1f2d4afe2b894a2a2b714e42c65119964e12446f450f7834213727c1d0f71ea63e0c11e8f64a1ef4464124824321ed446688c823f22b5495e1249108a303010411e918123063ff640884cb1ffa0f928c0c1f5047a0bec8c14fc5946a45b411e91e69dd706847d74e738082132c17d8bf099ab44a412491da97e74414908924517d601042658bf1a60a0f925f5d105248a0bec8f84bd7892a123c5894bb380ea08d25c2d1f9227608f48c04b3f91ea2ce639892c49573132ca034aada57e0f9251dd3250b2528d6898841b2251264e2ad9278930759fc48dd391037923f62b3857f114a49b4a7594d491d70b84a2648bb871a19cca5f96ba916b18a4371488f8f225e1242ac387069a49f2355c3b5295519461c3888e8c1b09bc42a93e68b930e440d74233acae23f2105c2330462167ca3542098412082c008859f046d152603088b488ff00cc328429d87160a7223dc39f2d0d087601e821c82130424b64428f85d60a3a11cc6b52c05081e1be80950cd20dac15642038ade546a0c9c3cb2779057e2a885c882af0fa40ab802a827f0ebc66a4103871608e2063c1a72ea90306b78815f09ae04fc26e40858aea4eda025c3950361001e06386d100960214a1f890922920e6c3668929000e03f4080898929e2064a042c0070952031c368804b08fa116423f80fd020215ec04297f104d209ac80581fd130600ac40980c10e861e4455c81270126158448d40c583164f1a060c5b707b21b342bd879d11765b8c27e8682810b001c25480c70da2012c23e845901fa0404484808522921ec4c1688b32cf61de436886cd301e262435586af0b7600ac10385e0810b001c0258127018e1b4402589092292031400384a908fa116423f80fd0202040c35986cd0af6024c3ce96e3010a0b844c18a35073a5ba4aa09592810b15ec3ce96e3073a11641de982d2aee241c9fd8bdc8097031c35586af0d661b4400384a90af604d402597f104d250fc0ff826b03fa021451880e525b2009c4c940858da209ac0fe86b3287e03040ff82692fe21aac35786cd0f3a1cfc04280e5073a009c0d48bdd0b760cacbe840858d5e1acc51892d88097001c25480c70d561b44366860d08f60e6c4948a3b22922ab4042804b0ec63adc101872e810b55d42a485753059012e063800709521b44306847b07361b344948a3b2292159c09a855301962ab406c945d0d5e1acc0c9819b00961d8c042847511d52ab60ae8ecb0a92064a51dc6ab0d5e1acca5a823505c20084ad789938e5e1d8a23dc60d000e031c25487b10aa604d4a2e80cb0d5e1acc3688a3101ca08d423091490ace1d8c475971b305a116422d847b2bc923ae4758741305a168cabd48eb8e2a15d4b4e848327ba2fac0d1890b028a58c23d8c15d2b65183600384a9018e04d40e486ab0d661b44366857b0f3a1cfc1ce96e3147645243d8892901b2036c30682e11306264c5ee802b2ffa23ac22d8411305918361ce83bd17ba3adc29b88eb04060a643064993aaea264c28d89848f63001c25480c7026a1acc06081c90da21b3435786ab0af61e7451d91490ace5b8c1ce873f0d361ec400d802303522f74298852f155a0b8418683832ffa05141d0845b17c61e34b4b925a955b03042bd879d073a1cfc34d83bd070655dc16b8907155a066c2808b3f2f222ecc1c483a917e653cc1378854955b154c06581a303325a745f18bd70ace0e241d496c103611ec61ce97e901ca0dbc3d84a3ba88623ac5ee497186ca0cda3d8c39d0032005c0278bdd009a14dc2f096da8a930f5ca1e447b82b2066c19c96730c0e0d9420a8aad08b50a761ca97d8818f031c23d829d0c7e50fa14ec0c7000e11ec1cd84a90af60a7436b95890c7a18943ad8105020208d42a482e1281a0c3473982ac8d072fd451f8509146d1526ae780fd0202040c1cd8929024e0ab41bb944d061a054c0cd802b07aa561c5fa8a3f13da59244a8429d800e12a4063847b0dc61a0c344829d01fa040408281030736049cba187b105c22ae44c18549229225c44c4802a92e30e6c0ac82010611152659c854908b24bcc4b8498382a605f40d149718402015a3d8c669012a53e48a495cf12e20ef43d89611202a260a3d8c39b053655dc3d894611307116cc1647b193061d8c3038740853b19a404a839b090a5f1c09a8a7101b6036414e97990c1b0f54bd8957708260dca23dc0c70f22001c254847b0c7e5fc4a0581ff29be1b8c34b81fd0b66117c30680830f62041407e97fb00562ae43bc97a511e91ec64e29381026a50aca5b956f08b623d2306c4a90dc607fc34b85b32fe2121492b8105020203f429c97fb005656940a9817d028511ee3068669012a031c3c897e517e21b5c00384a90af61ec408080fd024e11ec2ba87792d3a4f440158159034628ec2b092f300ae177434b876d24ae13dc9ef4a3b930613ec3b1447b818e1e4400381c90952) (ReplayFast.packedGroup 6 0x73426e877128a252823b8c1db05560c3c34596f70ee2273c4f892a914091dcea0d803b28221cc4394870d03e243dc094877291672644abe8a208ee74c642fd84170c9212a4a0884f907aa06840e6830f2dee22cc3b99450916752843b9c9ef0ee3105c45983410a2a2762386c03b082e0fca33ec23d28e1164e4bc897d067e25d21f1cafd235d0f2e11e915083e31d6c8ca41e9a58e0f7204cd2110836489201dc03b0bae17542ec875b03d2211497e809923f244ec90b813b24a1026631c80f90eb616f42ec85d7013200ec0f4884525fa0f2c8d0842903e10f2e51a91a1083601048f39453246107a60f4803b0132175c2ec85bd0eb628d48d0841b0082479c9188ffd28a5079e8ed9219225243440f3916683e3444402081f103e63f747348bea83d317ec31c80f928221cc4b1a863727ba00ec2ec875b0e86454485d9195222247440f3c31705f60d4a09ec7110b324fa209dc04128a503e601d809903d218e42eb85d50bb218dc2de875b0e8603e409d813d1f5e3d5c7c381b78082132c17d8a3b28a504f63ad85bd0c6e17642eb863903d2026401d85d501f23e4409dc425086244a490c91db0e8600cc17d81f328e2202c4078315250223a4386859924124f74962916727d2434207cc0f91f5a10c490b40f98e8603e4212843123b6482490c912927ba00cc8689471062a0c5c962916681f319cc7ab8faf1f22132c3dc8041155900ee04c86390bae176431b85fb0eb603e401d8cd50862106c9668f570e6208f4b1e8f97010608da01dc5d70eb646840f381e9027619cc07c80990c72175c2ec86370b7a17ec3ad842908362fcc09e87312c6a3f148c090fd27ba39a4236846b0cfa3f24808909b00d244f401d8317056e17c41f2929d044104f620d85bd2822503473992308277026431c85d70baa17642fd875b242e2e1420d8075046e48bc398941081f3079c04c85d70eb6476c2188f8701321d6c2ea85d723b6106c21483cb03d218e42ec86370b7a50f48f891e7223e47e48fe846d27ba504473481d3008219ac33987730ee240a4864846b0e623f841f28063017247ec96288670f4a457c3ea8837027a04ec15b80f90f4e06da0f3c3e31b8a0f8c04c85d90eb6079c2c9919506960d1463d8c8d2c221cc465e850b1985164e04c86390bae17542ec875b0556313c2c99515230a39a42cdc41b230d164e2ea85d91d6e079c1f180990bae16f43ad874306960d1469787311ace44448e891a10492132c20d859b0a1e3dec2c9880e989f468421491ba947344148f6886f85fe41aa385d1d508623dfa2cdc04103e9164e97588e90a42164c27194112461079e2ec875b0b36444404c86390bae17542ec86370b7a1d6c3a181e7233a463492b841b047a3dd48d3914b167250420f3c1e703ca0a3451c870b10de10a48d0486fa36e21bc8cc4a39aa2a09247b68f7910df0f9443785928e171c2c8c28fd1047a04bc0218fc122851c2e20d83e510da23a42c991ab1cd23f6a33ed129099644fa2cdc5d70eb6474426591a088f74644265918487c702642eb85d50bb21d6c9c2978508f61df42ae83e30b3619f428a8d530696313a33ecd4f06965bea2cdc59b2dea31ca2cdc515195d0f8e6dd85151b7d026631b8dad0c7218dc61487430eb616f431b85d90baa175c04c863914720d2c8fe91db23f2447ca1e804103ca0f8c435886d119623a4385859b0cf9313e0f28a3da236132c8894a398b7a1d0c6a09385189e30d41a28a3d1471313e8fe91db223e50f4020859310de0f8a51ec7150e624e141878dfd028a58442b5838b1bea53542ab928d121528e66c593851a4902660f486390bae17542ec86370b7a1d6c62a8dad147202645fd8eeb068a349204cca390eb618dc2ec85d50bae18e40f48dad147a303419f91db23f2447c3398098947b1d6c31b96f51b5928e638a875b0b7a18dc2ec85d50bae18e40f48c551b5a1cc46a2838d0752313c6168a39147a0d2ca6691db23fa47e488f88590dfe19ac93693790f12219c34f88ae989f18dc6278dac9a8b311c6a25325828a0ea46fc4c5598aa36b2775d1db23f2447c33980412a993156187814518aa0e8c6fcc38d2ac9315662a87311b0131566278d8305c21564ad783a91176328a627c715188f0ea42b59505304107a631c85d70baa18c42ec86370eb61c5462a93fb03d20c3c0a29431188e30c46da83451b0e1cc49928df8988f1d6c2ec86310bae18e431b81e928623bacaee8cd528ba313c2858c46a8bb1cc460a8f91084a48249ee92c5280f434418b91669dd7501c2ec81e9061e1d6c21884cb1dd5501e0f486390c62176420d9407188f584462354078bb218c40f4943128ba0d14a0396111b35501e3ad86370bb207a439882e10616501c8d7545dac22372aa18c75b0bae50c4a1ed62323f950c63188e090bb258440f453258ad65354485853b8fee59fa0f4c6311aaa1d6c31b85d90c6217542eb863918aa4feca188c311b6a0d2c0f4970f1be507a61a591fd098e0d2ca1e945d0ee24c9488f81e926ee21b4975853b0e2a1d0c28e8ab98ace608ca6a453b89ba051455c85650a76496a55cc743157151761a591f8a86318c4a188dc0a87b476c17d9128a8631d6c2ea86370bb218c42eb863928620d2c8ed911f264a106c21881e517d6479c7c38e69055632c2a18c6390c6230f2a06c5d70bb2))) (q (ReplayFast.packedGroup 6 0x17a42138a030bbe3b14627875726fa188435d876d0ed21a3c76c4a039dc2109c2f480610476280c7598eec9a8b1dacb4d44438ea23c2a158c25904d23494762853d06ea0dec2a181db0bb2338c158862d0c5217ec3178335088613f46a28d4b1ace360c38d8f329acf0d1c6ea8f329a9736246fd87251e6535163b4879a93db352c6b88d31068636da221c1db0bb2338c2128ecc8563076c2ec8ce31a4a3b1415882590eda1dac51a85bb13da3bf401a8b8504761dac2218d670eb63c82221ceb91e3a4e5440d87cd088527b629e837506f6150c6a2841f1b460cd47728e5f0c8627b439284fd147d397e72f853d0a861c9438e84fd1511397e1bd8375066a14f42a184fd13e9368e6a2841f0a6a150c6d1875b0c86135c51b84cb1e61368e3b58d678e6e062c39c4d4584761dac75a85f71a8a3c346b387370e72138c18a8b8527164e0c0954d678eb63c426a2ceb504764e5440d887b2695349612c8e4a99c71db43b583d52e89313e213806127c1280e11d85489147180c51a8c4e8c3711ac72f443388664db2278c8bd26021262201c5bf0d7a186a158c37b06ea0ccc12c823b0a7a150c0ed82690bb20ac450185e30c5a18a42fc85fd0a0e100c7318ef91d823a844518f1c88073d141ba837b06663b14766837f06ea0b342018e8f1d7a0c6c2788ce30d463682201d32b103621ec2018e9299c7338c38d8cdc9407076c1bd83750666096413485d905621db43b58a351a4a16ea4fac9f50e36280a692c3d506f60dd4199823b170a34943218d671c9a3ac474b8ef11a8a3bb26b3c53d0a860f542838d671d1e3ae476084e9063627d26b3c3d5170a14f42a185071ace3a849d98e9a9acf0f5418b89f514061c6c7318f1d1e1a351601a95489a4b14f42a183d50a0e0dec1ba833313da28fc66ac7251df23b0418b8ea0970b2e1472884251df92e1620d84311ca90ac63b6876b0a7a17ec3a0952f0b7509661588b8504b233543038a35085e3b2266ac4231d9931562118ef084b3067c5c282b104b2097c62a853d0a86141c1bd83750666108c7788eb91d363c745f9831709da1d8c6d14c5584b2067c5c282b1008e08ec0ed8c55086a3b4263dc42f086a3c0262ac41700ee14f42a18501082a167c2f183d506fe151c1bd846d0342050c01580c9276a10bc7868e991d6a3bb474484ed26bd313e2358f0097e71d2c3ab8ef897e3108c2178efc970b097c76a42b184be0ac476a4b3f833e3a72158cb8504b208ec9408ead1d8a17ac8228e93167e3b9418c938b1d9a3b14772874d008e0ac476485df17d711041f942b1856206747414b3f9d8a2cfc45f92c726021db42a383810a7a14d40ed93271d9a0f54303930b146a17747648ed913463b825c2c25904be08ec45e8ed51d5a3b1459fc5eb200e3b82556c6031db928d63b6876b03b60f4c2ef85ba9347171c1eec4cb07b926462f485eb1d7125e62e185c11e1525d603a804704b202d2472cb270ce62caa201c06b09e2100a45cc8f508ca4e9a1adc3772e4d0af61e2835b0579210e351916890230e9c2b492c8901f0e5c339815e8ee70e74a5d477190b61c363fb88fb11c24a12291c3472db113e62e88bf083eb00f42e781f487c74fdc27585990a46079e38888e5112500e60f8875b0e86105c27c823b0c7e00e40f383e30e1a097c12e917722ce460c87e84cb277a0104a299411101e138c97585210af604cc257470d8eb600e451a45958ee626447cb43e38eb600e48d0875b0072105c1f193dd0ee10f8e3ad84f9086216541f1825f1ef516563ad91d0827b0bec09e43e38e861d6c0f884f9099608ec45c82fb027a42ea0f3c23b082e12344bc809904be0974a0893dd09c60f8c21492192252079c8688843062e01a43f5939728e10f8e2149166807313e43ad803907c646ec20b84210b2a4f743864595955a09748b643e3807213e411d841703e200ec3ad8595155a012412f83f507c62fac92284c70e8604f40cf90e287c700e43ad8595155a10841f145958eb600e42ca84372375165657e8974827b0c5c1a98843027a4a042ca413d908a210c472928102791c36a2286eb80a6017e02481a28073105c02f803915fa105c9ee938680bf00ec1f94039a8aa1d6c7ee84f90eb6268c8a8805f09f2097c3ad86eb00724442375c05f09f21d6c0f8823b0dd647443a1967528e11bae27c825f1171017e4ba875b0e8600ec0f884f9047618fc4d1805f167d19f63fa81ae80bf19f420b85fb26060fcc86c84c7005a014c386947128a628ec2e78315101e204447487cd0e221bac02f4b3f884a45b202fc02d00be024408984af13261d0240ac8152715268e12e8b3e8cfb3ebc212923089f31d6c27c867d00a6012420b89a3167f3dec21291ae955b2ab4212843724492ab67d184211f2d1c367ab84252261026604c92250852482233ec4170eb619f459f87708cfb13e43868417008e00b43ad867d0ee128ee17c82fb210d1dc63b891ae8cfb07c43ad874327ba47448a8911121760c5c33e470d8eb628d227cc75b09f21c3451ac975086246824c8c431241125e64bc8f9108523e8a4bcc437086248424bac75b1ef51dce20d84251f2113e63ad870d09f21dc620d91a081330fe4210809889f31d6c27c91af025a506a27cc75b235e1c3401d85fb082e19240f883d52822506c394873109f212a43b981290342) (q (ReplayFast.packedGroup 6 0x1b0415885c302f2186445f92c7200607a415885e507fe1b042e181790c3222fc96383dc82f30f543b581db0ea21d2c7968f2f088605e430394d688ab0ac472584551e0a3ca44d1886d0fce067c0d08e9d1d163bd417e93d488ab3b2477084550a8614d426b83ff0d8619a4246851d0dc635a228ec4cb03fe510c3598e0888ab0ffc1588ead0bd63b844d18751258e22fc8774419acce116c61443ff8916096476a80c108aa0ffc77e88a31e110ffe22a8ed107fe122c20c861a87ff122c76883ff0562183c0439667006a179c33b44559da20ffc35e85e508aa3b247258e6d1dc1122e0608ecc88ab0ffc2df80c10562106477e8ef10eae392445f92c707ba3c6a20cc1ff088a04ccbe543ff9db2110c36d8ee886e70dfc1ba92dd288505e63b68769303d03060bc80c11da105e606083f903fe1db42a3876b0a7a076c1ff81790bb217e42dd8019285e0dcc35c84831212043c1ba962712ad0dce3688ee882f33b54060841908860ffc76483f9056207fc1b9890902f2400c433886b2602223422a808709164c9c24d86c31d75115676c84550d8637a220cced507fe106406083f90a8e14f4241817983fe24247358ead009a05e406083f903fe091c7258071024a526220cc3ff1d9205e435d841903fe3b5473b890909e31474756448b81820fe40ff81131c961144a58441980ce045c20c44438eda1da49c743ff87f20304c0b43738a8e600a0bcc5350a86135c0bc41e983fe3cb45388e7082f307fc61b81ff018226241588c2907f21db43b5853d0a86076c22885d90b7618ac2fd8c3f09fa143461c412b8c7a55d2060c48b0bd205e406083f9056207fc3b585350ed2150c0ed84d712f207a42218f0b0c3e22f446193011ffe126474c8373099e3a240ce84571ca20f8c9a5812b05de3c342718eed07fe0d4c2cf928686e73c2c2a1853509ae0ac40ff836d06f630ac22b819d1d120dcc77641e9891605e42a485e9056207a426584cd1dee39847468757033a4bc42788e9e83d3122c4bc85430a6a135c2f4817901820fe415881ff1856115c369819d03d23bdc4768e8c83d3227c0f488be8da717a41fc853d0a8613fc62184eb1d2e1d5c80c935c891705e406083f9056207fc29e85350a863c1426b8f29099630ac22b848b033a13fc74e84eb1885122e77a8f2906da0dec7458373861a0bf45ff41798182599c06082b102f23c147948b3f1dea1d542e684eb2572068474541799dc205e41b982b10bd21d44245851d848a3b12245ceb509964fda1b9c179033e3a3c1228e96801313a4004889482f3150c29a84d702f203043b183731dc905e62f482b103fe4b6c0bc84991d2505e60ff86092c6a0c542a183f90a7a4b6c27f87150ea21234158876910ea21e4963831325d6122c0358ec909964ddc0018178891707fc96d8e9282f313ac28e8e2702f2154486d43ffa6021db43b589850b7618249938eb487c730d4615870917f5030636983e301820dce2a1853509ae14f41fc871509fa3b242458ee0818314f41fc85430e2a13f42ec81ff0eda1dac29a81db0c5616ec1b9802700325c8c0608ec909d229cc2658ee087c71b4c3e985d9056207fc3b6876b0a6a076c471862b0b760dcc01380192e46030476482ef0e86021c77283e325b63b84b3083fe87c73b8474985cd09960f8a471cec90a8614d42ec84d703fe1db43b581db1dca17ec2dd86470dba3b842658a7b0eaa4652369c7d311c607fc2ec86d3010e0ac41bf8375132230cc166966118621a8c5f649918dba3ba2471c1ff0bb21b4c76e47d39c9604cc0ff8e4b089e52c429e83f903fe176436996628917132c3a384e91c490ac620b82b1091643645c246d38bf21b4a245c2b103fe011c24597230ff2238c5f88f1889171f4c038853d00420ac43b685470ed6076c471848b1e32176450185ba89171f4c03982b11d3601d475c80711cf6027417781ff0a8e14f41ba837b132228d40e38245062e0ccc5588b4501de4bbc5f4848b0c221acc60a48e38846238a51ac2b118a9238e3e980710a7a0ac42a388e31daa280e2fc848a91c71f4c010876d0ed6076c51a85bb0bb2106c78247d383fe011c20b80b50266105c15890d90b2f165c214841b1e29165e77e84211e010ac620b82b121b23b22006c8e311ce22bc3e9800d01ad0ac621782b0884f5cac2ce42b19daa09660ed85d919c507fe12c82b104b607fc501860b146a109c21784311cb5109e728843b1e0907fe2138ecd0b2e07fc69282b104b608ec0ed83e10bba3b546278ed90bce3b42627c0350cef3b1477087530c424e8c45f45e78d7a11ac76e45979d92109c15881db0b2d07fe69282b104b608ec0ed81ff0bce280c30583e1146a16f476a86c30c3a22fc96386771d91280e2138ecc8cef00d497c45978bbe165a2f3c5e70bba3b622f3c4270562076c2cbcecd07c31db43b583d52a7507fe69284270562096c12c876d0ed6076c2f18a3503fe0f8478c8f2707aa17742dd43e18562096c69285e3146a09640ed81ff0bce109c3b68547070214f429a81db1d9a3b9476c83d50bba4c2a0ffc1ff0d863b520ffc48d0bc608ec3b6876b1d920f840ff85bb07aa115451943e18b1e165c01a83e110d64b1c46588bf0cee3b543108a030eae3bda501c7010e0614d42a184d71a9d109e12c84271c9523f62a888fc884f0ac412d8ed50476) (ReplayFast.packedGroup 6 0x2641e984a3039d0f4e1ec812b813200642b383d507a610e4452861f0aa615fc246845302561f4a30fc439114a009c04c80190ace154c30f857f149623b459f86828873009c50a809900320f54938926d09be1c54451925902c6140c21c84ed147d10e604c8019142a187c2a983d524da137c38a9271114649640b185030cee159c4a388ed0872229c3fb925b028a2a5c0d1494789da2a32451d26d128e285404c88a30031251e04c80190cee187c4b588ed12b6153c50a85670872257c4538ffb0fee252c92d9709028a28b44a346e19fb2285233bc61f14da19dc0d287690abe5a5233bca15039600642a98a530ace0ea433b8439115a1f043704b8587521b825a2c8592a7d264624684808b8749c4936925913225352215c5c308552cfe08783d507ae1234b2d4aad892a154c4214a858ace4f9a53bc49510870ecc42149f5a04e5d948e748e3895a238a455d605047e09348bf42bd91560af411e945e937f0f4c26e460d872a0ecc3064363876a0d8a4abd74f25c124c608282ce921f0f541e986412f85238e31e86e6912b0a348d946d386fe1b4a418c89513ea1c94544461bb056441215ed1410482462a087c10f01320062087c8e3057a12ac08742bd9262159c30d810f0d360f541eb86b3137e0ecc3c6890f1222244c41888090f8233144ab8579090603a415e8a148c37043c2a9848d0d36606c30d4753891a1a6cc0d474d83ca3efa3a4d2a529e51d163a68745249e1d248fa47458e8a1d4c8ff474da3fa49543a6924c9467032c09a4a0d871623661d283c4912b1c744fa46d381820aa2237c1452cf1043e34d802701320064087848d08de29dc3b486d3094628342a9981a8da7026400c81cf034a4a542a6981b142919de3698676821f043c0138a3307b30f541e98894821f1a6c2d985ad0d72043c4ab80990032159c01383d507b253cc1da89111012215c0de81632cee2ab454288d8955b0f5404c83d308a62a5e05781ce950b026400c88ed0aa610e2087c3d507ae15e40878482823f047c0df489588a616b42d283d507a622542284a83867e0e1cb5c95449503154c1c5881094f72f5c88c4a778c3e29b253ac34706b129ceb36833294e30ec4ab94a678182509a530c3b92995294e1ea83d9132924061cf968491ff0e7ca4d4863869a1c0c1c6890111fe24141ae8862946b216c7a34a2d85c2280a503c68b26f5280e1ce830c936b1e840bb48238726208c9ba49958aee5eea4c8c1630e2a140a2e2c34b06b110e634183d507a615fc24684530d060f541e9848d08721712451d26d0ace228a4c4c16324b1228ea6a87151145186e3599169076626d2255c3d507a612b430d4099942a238c1e989911312190431e80990aba156c2c4861f152e26545408351287902664c888e3095626444c4857301321b442c649a384be083a4c8c8e3093e15cc4c8858d0aba0f541eb848301d202642d985ad0d72043c30f896b145a15bc1c592769323238c24f83d507a6114c4c485ad0b4a26443c988949323238c24f80990ae60f541eb84830b5a16cc35c82c9021e1a6c07483d308a626242d288950eb6067c45183390c3e25ac54694e9140d26261ea83d311c6261624f845091c7009c51948d98c3e292a3edc2d929c91c2e2b884fe8beb469c881828d1fa5160646c87db01ed009e013858107aa0f4c1ec819f03421374b3b88e28b5315742cbc5710b19165609980b48b030f4c1ea859712f2160420b85ad0b4a109421885950c8a19243a1870b0072481c9028a610dda08ec218842507aa0f4c28785150bea458412d91210066173ca2982fb2ac516561e983d50b2e16a44bc86dd0b2925e6212843b0862480a49bc41b08463e3227cc04109f123b61e983d92e01165e1ea93b70b2d238e5fa8a830a1629d2451c3d507b250722cbc3d31ed916061e983d5170a16a42cb841b084a393c2c0486d885e3e522cbc5a907a60f545c285971ca616022cbc5a907a60f545c289370b030f5c1ec8580887318f422840998ae64f42013c02707aa0f4c2cb80990872162c20d8f1e8b2f009c1ea83d30b2e162c20d8f2081330f541eb83d307b221b404c85818b0e16042a5402787aa0f5c1e983d9004e123404c85890b06165c21c854a8b5316a41ea83d3114522fe1d3955e9147228c7c484211f15228e214841b1f2516a621885a8913f229c98a45e783ae076441340298c8602cc22b4027804e162c2c385e6804f0f4c9088f011dfe21b2010c3a90785006601480210032009cb5a48958166191a30fc61f10b6608450a461f87a61fdc47d861f2cfe4a142678a5290db160c2c492948b8b21b42e28a8490db142453b85c5892a02bc2e247d394ce125405789308da7142428b8a888cef29cc2888a7a8c3f1fdca98967e8c3702bc22945e787a63c3c7888581252916a61ea83d3086e1094900454989a20f922a3c0432b0910ae801842b1fed14762cf85a881230454048448ba5ca0edca9e4455872e19cc2a8877688871d4ca3844198cba5a7c34743ff80aa0304994953687bb1cb427e41ff898e5182060c0c128c207fc06087f906da0deca2642b18732208caab42599d9a13a477241e989fe1cea060c48b03fe0964060808707fe1234158841882f31afc9d840c1818205e412c8ecc82f3122c22a8ed502f23b641ea876d0ed6076c2ee8aad0b7505e676485e507fe)))) (q (q (ReplayFast.packedGroup 6 0x3156bf389e898a3200c93887f710b25d7462849f198a20cfcb8489f098a35c2450c4c4fafc227a2524c18b09c11fa63c9855d2f0a13743b384db0fd2456a521c5af03ba16e439b8338932f290c4e987031491022617c808925e9250638a81dd03c23b1c4a0818b268a58dc4cb4c4386ca0cca618c0d312d926a606989a8900b0cfc4024c2d815207e413048e591ca2b12615c9371f11306e7a7824f21fd305e170807901820c2a606c15d132530162aa885298030e9cadb93e297f740dc275905c97eb0e9c1c5926697e7586424281630d364d5a5f8d27f29552fb62b493e2852b034c14a951c97d70e34ac64be9880a59da053c27925a20b2c94f80a7054d16062c086a897cf0e2ca10835897af1fdc68c453b828a14ea5e8d27124b12cfe2ae8a97893e4f4a546c55d0ae21634bc289932922528c0298e8495131fdc949967e85370a6c15083828def17ec37b85b294db0c6c18b914e94a742e418c909c949702ac050802a948b4ccc9aa4a3faafe1b3a51bc65d0c0616ca048c05b005e024250ac38d2fbd27ee48589110fee20240df88f7acfe23dc74a41578f2e18fc37340198032055a4f2c0192a0125be00c896e937f0064be249ab80325ec24d1c0192f0d063600c818c931f0064abc496b80325992302c0190c09060600c818092cf0064a50495f803251424adc0191f65043600c810c92a30064ad5494b80324ee24a3c0192b35243e00c95fc91db0064a6b48df8032524a356c0190d591cbe00c872e831f00640c748a380324b523f7c0192a3d1a0e00c94c88c47006499645bb80324c822d9c0190b7500ae00c802a86e7017409b87ef06e5003600687108b5b01245f54593808e268a278c04907e10f8e9fc8337046107a6060837b06da0c2c0f487d31a810dce01993ac84b3030475241e99dd209640f484231d9a10d476880c106fe23d4305860f06ea0dcc96e96ab06ea0dec771862283d309640f483e30b2616b4278843b1cc116b621d8e4c8b2710ec72344f181820dec1b6830b0c1e099c27883750876391417d84230b2639549ee83331c860c5c5fb45958ace23e4481926d10ae1e34360857e87c7096430780c103d2099c2788c2883d3067c06082590c1e098c27883e31dd20db41ba876906f60ccc0f487970b5a303461a8595185e306c38a84df071a0c2c4898bfb0f8227ea2d6c3e31dd209640f4879706ea0dec19980c10c1e098c278836d03420c247628ead1d063a4cb7b850f0bd64d7a0f4c37506f60ccc060860f04c613c429e85430e7e07a42c58bf30a02165460b8c510e4a10d479241e98a7a150c0f443e384b23ba41f18049033e0304307826309e214f43b485430b6616b427f8077016a07343cf45ad86f601241ba83330ed614d42a187410b3e16b22d9c60f01820db41bd8bf306161d8c3e98c0683d335140f4459586ea0dec1998c0d0a7a150c2808cd518590f8e1ba837b04b2067c19980c10c1e098c278836d0a6a1da42a1830b09ae165460683e31dee3afc18b8e9e8b2b030412c860f04c613c41bf836d06ea2fc463d80771cd211ac15382cd0b6601142ca45b3891a03041bd836d06161da44398c0518122f445f386a311bd16b6a0283f48b27398c0608e451c9a0dd41bd8e47066a08f4a1642599daa16b477488a30a6a150c2d982590bae135c77087d31c963b2426584311a8509663b5876d0d061d6c451837506f609640ee833503ba3b14b30859284b300643b5876d0d061d6c451853d0a86338c2dd84fd0bfe1f4c12c966118011a0e00c97d30d0516ce3b48ee90b6623b431a879a91db150c45185350b66175c26b864d0dba3b8476887d31d92392c26584371a8516ce00c80c10eda1dac2d948a381820db41bd830a8b67228c67185bb0bfe16cc130864c8b6718a42d948a38b5e5e323e9c0c11d8a3a9417d8ee08b5b3b54774837506f6067c0d087d3008604b47e083330b5a21cc2a1853d0a0203041bd836d06123b141ba837b06663a4c772831b09da34a23e9c0c106da3ba43b6837f0ed20a9c41887d290e703044398ea71d520bf473e4873a61a0bec17f8e869063175434847d38a6a150c1bf836d01820a9c1bd83090ed21f4c2448cb518e213649548caa8fa703047528e6b051a3b62370c5ff04ba58d2348c6d70d211a0e31693d68b5b1d6c2d6467780c2109484c46238b161cfa30fd3070781170e2ac81028b6f14d42a186228b67193436886dd302d04c609880e28b5b1dacb2945a58b3e1cda29fc3a70716154c92f44ab88ce49cc6624439892a4b221ecc019055a0aa405f92e680f300641db827905c24a3cae981a9040e38d401580792e510f5e20793f487ab0ddc1b4830881f319342fd80f90c910f4e0f28292814f00642ee80a6825700644398092821f36fc6a980999c1e215470c40278946116a00cc099003219dc50a83d50ace04ac08783d3004e29144a885170b8628dc3fa97d7137d0f4e1e9810f0256026400c850f0a2229121e9c0990032043c0958a3f0a362a22087c12b142a0ea433b810f0b6616b42d283d507ae16dc1e984a12cba1214240981701d214fc1ec843925ae12acaac8e6724e220c438d88590dc226ac1e2928f070e2792255c3d90256026400c86770a22259a21cc4ab07a50f661ea810f07a6128424280e907ae5974487812b142a19dc4af8a89131e0d4414243d38cee) (q (ReplayFast.packedGroup 6 0x25341da8927067a4b04733891101d22024b72816312a61ce462a937317e6286420285191415254e0ee81e126890cf60ee81e10e2a1c7438d89e9067a28724a4c79503960ea44a98961071615bc6008949138d254e4a9896d2c8e26f24a9c1cb07522526513838b078a216493689530e2a29a493681dd03be52ac52e894909e60edc4f7494983ba07844ae8949067b062c1db833c94bb1c744a9d2c112a5289e3b986d893671e4c52e49279366249c51396291299359e24a8a6499ab1a8c9ab4bf1871658fc5ea430983c2076c1cd830895170d141e14a87a6ca137a53fc38b074e29ae3b883c494af07740f08ec6922f0e2c48b96d892d353ec2c6442792d226842138a6b075215641c583c52abe216c4ec89418fee25024d0ca6b03ba109cb5b83653032072c4d08a4383b60e2c48b83c492d3072c0ee84270db229240ed961113420734b5b839b12d229fc4d7893d0aae49824f9c38b2b6d276e1cd96b6922f216c29d830e884f109c48b86d912d3076c992830e922f076c36c9611071607740f08a8b14fe15ac1d48557039625a448b89db13e60d941cd8333135e058c0de88030fee1b3c0e6893c93e71b641c581e103b60c240a281af2b921fd24edca8b2c92281248bc56b03ba07840ed87150e4a281419c833502c60d940de830910060514946473787465b74a68428990b2216c42687f70512012a213c5af0b721cdc4f983a913b62a1c2b58a570ad62a542ac891707520e2c0e881cb12ca54fcaec82b12d422f9c081885902c605ac2e3927124da290c0df92c129e6278c05c87230e3e194c2134a57952a07740f08339066a058c1b283b92d6e25944f1962d0379276e1d485b90b5e1cdc0ee81e114ae0d3419c833502c60d941dc96b7128a276ca55926f2dc9295e1d48a5717e22a2a52bc3a90716076c2ac8a572d422f9c3818145061e276a52bc3a917e127ce1d489f306b221649368cd52956295a4f9c9f3152a2a1c5008725188d27ce1a38a0513e61c6c6234cd5950e3fec5004a7990b249c493689ca94e70e34ab38774948707746b39672947f33544cc4a1f9d8e24924fec38b1351272eaac96d129e526a62b485530786040c42c8861019649c442b81bf0afe03a4246813493430e9c1d18948928359fc0a28992925f159c3c649198aa2557a1b1c85b0fee5472178c1dd003e07840ed80252fa627f40d0897d033e368c4978ec714e60ce48468a4306ca1c540888309123225041c489a112ca272c4f1826f06c603bc80282f1202d26861d096bb10b249b496089450f160d342948a3e923324e4490891912460e249609265143d24be49789a1033e37ec50081dd14f226a47dd4dfb94f2034cb544da3afa6067c4fe8da313d216bc0ee85b90e720c7a6d1c97d124e5f4c0cf81dd03c23b1c19c908d129a1c54b1b89b294a71c3c1ac49fd92fa5d1c529875b0c7e5f4c0ee81db0342067c1878339063e27f436c89cf13d2266449289f9071e0ea42b385530871294eba386432fa6068452949fd83ba0ce418f89fc9b1346543a181dd03b642ec8a8911120ce0c5c01e947123a1294e0ed830f14a61d82536c2ff20b1294e0ed81f10072274c51dca3b22210c7e6c4831f14a642aa18fc31f14da45026c4d19314da42e26b4c1110909359e1b296b6879707740ed9111079646526a5c74f21fd35161cb8673091e057a6a1c78d0d7e15fa66aca050ce627f253cc017004a04b406e49e799aa3d3a4ecc9d9152a279c3828a7e93b329e44ec870113c534a6886914d047e3de2692c75b06691a462da85a703ba076c15e86912319346687f8cd5848643b2662d0ff1ed608fc8a04a798e061c2453c4a91951e27743818a9098f724e449e87031245314600b81df03b60094b384c4f8ae25e024f8c5af0b4e07740ed82bd21fe4504324823f015e3daa4bec0ad2fa5253e2b9894e8db31b644be814513e2275a527c33f06b127c6508838707520f1442d87f72cfe29aa4bec6d912fa29aa4cec33f15265c1a4bec9d712da28441c983a712fa0f144c5d72110b125f607483a707260f1442c885b11f61fdc0ed897d24e25b940b1926d29e61a6c2b981db0b164e0498b8393251603d40d1497d91f61fdc1c996ff2e1925b60e5895292b315cc740494f8f2e3a0249fc55b0b191b660e586d912a51e0e31f97468db3275c2ae879303961b6450883a70ae616342528783070e38dc52747838b6a169cba09785073e1a4a36cc9d70f2607740ed86d90f060d94ba08959129a0cfc1a58949127e29244ae850b129e02ccb1d4783929a0cfc1a58949127e07840ee8333033e52f463d46d98f0607344eb94bd0db11fa60b196e48db331440ee81df0db215bc1da896d133a27a41c880d30fd21fd4938926d2dca5564662831b01d25d2c4d9496d870e0cfc4cc80d30fd21fdc42d8c4e8fd3005c4f881ab028a1fa248dc341069627a236cc01718a21e4c2ae81dd03c20ccc0b1819b033e1fa463d8cd512361df436c93d2923707740ed8f4d12fa25b44c583a70ade246c78b4cd5802e009406e81dd03b633547a68c311316053c7db4cd58aba16bc2d38a970c9131ee3c9855d0b6a169c0ee81db04ce18fc349877c98a3077400b81e1124e0cfc1d3856f124a0ccc0b1819b037a1fa462847838f2615749e981cd0f260d942ae87830b6a169c00b81df03b6009406f84a528c9) (ReplayFast.packedGroup 6 0x2ce6a41926514e929a6938926d2dca530c96049fb8ae25c124bfc1dd03b633124b9c1fb26f5252e25c9373167213fa450c05109b90dfe26a83ed26c10d6e45086b312ee15d41ad810512e50d6e25c82cf06b64b1418894a286b71cc41db937305a20d6c1b4837d06fe252a4bbc4b90aea103c1ee4973917e51d24a5c5cb1296239e3188762917f156c4a748a18c7e331c4509409094a12a40e748a18c7e21dc35987292e8e228445f86db0ecd22fe25c89c52a5a259a450c63f0ece1e5c082947490ef18fc3b14311a58a0c42196c6e70cba1ba2194c32d06520e0a3ecc06301721f62439c2ef1ce9203617394fc8fa7164c98c85d903b650442fe84470c92192cb3d89e488ff020c53440338b9e00cc23f82fb049220323c7c8cb11cd1e1e09b94188e271cac17483368b77157c3c8888f0d0e1a043c0875d06ce18942e585b28ac700ec3b3453d8ec200e43b343e18baa1df2195c29f05320caa1b6c6d50f3d081e0d38683040d06560e48194838f0ea42b38712832b0edc0ca8279059608b462892d10d3630a476782b306da071c5a38c2526ae309c7718c21076a15bc4bf897b0226058c0b58167066e1c543c7890b12221fdc4048e952cfe556405c8876838f0db41db819504f20b2c1168c51038e4b4434d8c291d9e0f8429e8c5b0ac6073462c45638aa6606c24681351dc602bc629850f186914f61db819504f20b2c9688c17045a314434d8ecf074e0c549ab94f3197e24449b287f510b220244b989771d2a59fc1ac9559017204dc01b835300c622821f0c36d076e065413c8c171d9e2d4413c8ecf16860edc0ca8c2916a60b2c1168c5125a21a6c1d493650f1a3b8c2b58b4a86db0edc0ca8279059608b462880a7038e081c1c18385182e30a4767836d07c22d4ca2b8b4287c30edc0ca8279059608b462880a7038e081c1c1838525a2305c34d8c291d9e0e9c1f0853d12e625dc2b7878d26ae32fc2ac89110fea23e40d788091d5604dcaac806313f514f61d3970a87c33024b6f8d1e86db0edc0ca8279059608b46288c1718523b3c5a38c272e3a2fe20e3c3b7032a09e4165822d18a2029c34181a707060a7c06d80d925a21a6c6148ecf06da2d240c68337038e1c542b18c411526242c3c3436d983a22fc0e68c3a814f0f843b683b725a209e4165876b0b7617541b680a70a7a04b4b33453d876e06541b6876b014e09e41f08669182e30a476787d3019614f46fd88730336071c7488b528fa70db41db876b014e032c1f092d104f20b2c3348195182e08b4628869b18523b3c3e98dfb070e21cc0a2819b066e1c541d3856f2e9a1e3a6fdce9118111f4e3e98bf898a30edc1b382e705d21a0c0534c29876e09e4165822d0ed20e7c6148683034e5c92614c39f0ed20edc13c82072026029a60bc39b182d22fe71b8bd9117e2ff41c38c51186e145461485091872154c1d38569102237ec1e24e3798a230dc28a8c290a1230e42a983a70ad20e24b5d88111bf721642469271037e496420280e902c6586245fd5cf18a230dc28a8c29074e15a445f8c3d0aa60e2c21c8ab7015e142461c881117aa12340a29503202a580245fcdfb18820e346288c37117e1dc4a9f48bf9bf6310445f8c51186e145c61f8515185218f42848c39099e1d8c92d87310fea3c4c6074e3590b2608245fc553117d38960a78be69bf7314461b85170a2a30fc61487912d4531465e08c3f0a22146c61c951918512f065e08c0f18a249c4936925909be1c54b8a84ed187131461d38c5118822f04607894717fa368e1c3946c98a30e9c1c68c51187251b46b3d27124da358e92c8c5589da137a628cbc1181e30c639897149783154cb248c3918622f046204c318972157c53294b7028a2ff419f8be69783592461c838b178254fc19f8bfd17af5464c084bc18972216442d93170a5e2f5a547d1c32d75225644a8fd494430e1c510496b876e25aa1d5c3ab2b8d0a6e060829a8a9300fc2a44937884a24da1adc36f06b5100e2f2840294f30edcbba492b818224aa534c0c12851165e2ad85968def078437b4a658abe49e252ec55b2921251e1ce88ea83eb0bfc0fa46d386e2251a2c9c5d90b250f861b686d286c307741f0435d86ba0d8246fc3b711bd29162ba8d6294430cfca934a1d87224a2a4b5d6c712d5259e2ba896694334bcc5e049e592be2792505c36f2b01251e1bf8946940f0ba437d49ef89722fa24e3c2bf10b1270e3b496b2937b049c153499d871626724d9ca792a7d25b6b2e854126a9258693f94f486070cfc16c830292a70e2c1d3856915020f1408b9274929b154cb4946c78716053c5ea43bb873e281a19ec33d02261da44a6839f0776554495043bb874225341cf81df03b6254c1dd83b912c225b46b389b3055e19a453289bd0ace1b1a4b6c94d073e044c0ef81db12d926ce08996f292db1a2cb7982ae92c30cf44fc825113ba0b64510838713860cfc1df8859239a1c7454789b302ed25360898017004a03744a6495d8aae053c1a68be692a70cf497b491b923627441a289ce929b0bc44c397ef129307740ed8fbf1f9608f47e74927880a29122dcc55d12b10cf62dc94ad02260cf4b7982f1079630c47ee45b9822616e41cf8c508b73044c19e96f3144e16bc2d381dd03b60bc47ee8647057a30c219ec1cb0b06162c3ca8a27022616bc2dc89491452))) (q (ReplayFast.packedGroup 6 0x26be05482c3013e005a4d1c4ed240d2686bc296210eb926664e396ba932f0a5ca154945880a1e343c5869b0e2a25124c7c4112ced261e38a971492ff1e7c0bb493d927a284a4bec57126e525562ae894e927b072c49e895492db0fcc52e496787e20fbc00898148efb4bcc3be493d927a0e2c2b783a707a20f3c1e2888110b124f61c583a70a52155c52883c510b249c493681bd02c624f44b2c4ed2581257e170961a87d71014b3b95872c3212fc26086d12ba20cf41f582f092b714c4b3b4951880a26524a4c92101d206fc73388090e2a2444b41849f12d925169e1965c927b29644fd94d492730e34a9f4933988e13b4b7292711c691d3e938880910b22444a9f874f29a924a60a28925815e068a491c0e9124310145f9491b8aee528a48bc1fb0c6a09aa30fc3a904de0e2430f491584f20d9c17382a9253e013400b42cd876e088c166837726b1243ebd98e1a91db01f447948df8aba1e1246eccab18e24aa465a48db9ab635ac71587091c7d22ce11e9146914708f4995483187520e342a883c30e9e1d54a4484de86bf0d7c145925e90473dec12191508fdf13b427490bc8f0f0144b91478390c2215c42c926d0752159c2a88d4316951cbe2a9838d12391bd646d88dd24da23ecb5346d9892a4b0a356d0bd09d2431a348c12f2ef107ce17f956303e516ee2fd875b0c89002600485ba8d07002461442078012081a302c009149517ce0048a3680f3002403c43d980120f622dac00919c5006600480188b6700244f245af80121bd22d3c009137d126600489a2831b00240c644278012263a1e5c0090c0906060048180870b00244b3433d8012257a19ac00912b50436004810c85e300244a841e18012243a0efc00911d9077600488de83b7002435641d180121cba0c7c009031d037600488a2805700243f7402580121a0a00fc0090b65005e015800987960bc40ee81e103b60af450881d106ca005c1a880dd073a002476383350eb62a544b283a7148500260ed82f103ba0af42da81d1002e03741ce83cb073620c4004801f015e3e0c508834506a2280431e8a3e803f28440e8801701ba0e744d0838506ca0f2c0ee82f103b60af411d85af0b4e0784325875b07520cd41878bd51165005e00481d106ca0f2c0ee82f103b60af411d85af0b4e077c0f0897f13e2450405786dd0da2192c8c482cd0eb60cd400b8429084246142d69186802f0bc44dc821513d500261e581dd05e2076c15e823b002e007c004833d004a03744bf90ff22824644a0d93cb016a1b648c2841700da17dc2658a4d10ce4c0424c85f32156464c0ce875b09ba276206ec1d106ca28440ee82f103b60af41e581e106a20d2c48d8d2513c50096004833d03a2284417881dd002e07840ed80250736268406e8949039e034c76389af13320d1448b4009942207740f08427127a00244d08a43039e0e8c50f4009884e24f41e58a1103ba0bc40ed82bd0476005c00f8923069625fc87f919128364f2c05a85cf0e0631ec38486d9230a105c3ad80092325109e0e883cb14220bc400b81db004a1dec1ce839f12460374490834b2d85074650882f103b60744b5b8427067a248c1a5878321fe46440d08a6c884f077417881db057a5adc0e88a110476007c21383a9124624f41a5878310464f2c0d084dd1265109e1e58a11084e289c3cf81dd05e2076c15e83cb084e284451396b703a208ec00b801f0dba18f405a861b0f06277424889d2884f2844348833d084e1a4419e879d07951a460ed81df03ba0bc415e83cb0b5e08ec2d386470dae0aa4b5b81d1142224e4491892106a25dca0e8c1db03c20c2c50881dd05e2076c15e823b0b5e169c0e8864b015e314c4bf41d183b6077c0ee82f1057a0f2c3c386d705521b4435d8a1103a21d6c3c889d706961a448c890ff231e45048c985c703ca17c432986ed122a22bc46493b08f0f0f2c50881dd05e2076c15e823b0b5e169c0f086470c9227c43ad80af06960d141858def2cc227844e792a114ae0edc19c89451362058c66a478385e207740ed897f1a520bec4f3473f815e001a1e5c3cb05e11b6617881dd03b6440c8a2823d230d0c26267803d0f0d0bc639f898705e207740ed826112fa068418486d9067a27a449146d983ba076c4c382610342067c39f8d89130e0bc40ee81db04c2068418480b30e7e1b648e889e91522265c28d89e28e7f249436c898705e2076c39f839f0f061e8c36b82ab12fa5bca492d747130d1e0e4c382f10e7e0e7c36c87828e7f1b644c382f103be07844948669012a249495089c30e7e1e0e3c1879e924b261c1788929074219a436c89870b5e169c0ee81db04c609844be86d7033e5dc43ad8339063e27e4492833d13a127a60ed8a3b2329276e1c3891c93a327a45a58a048db3076c0ef898705e21b641cf82a7039a5bca36cc98705e2276c2138a2b130e1b643c181dd03b6275c4e8910d04c246440d0976e8db3261c2d785a703ba076cbb8898705e207740ed86d92d220c224e8ca290e062742144c289077d37ee065925e849b543c1269179047e3e92126c24d04823d92513ca27084d31662ac8bea97ab05145ea4c5386960d444f14c51826e00dc3ec4c35847a45fa612d1f522be090488f48ab9e760a347d642479156581487e82472271308616c8826982f52243554b5182c65aba5a5c55117d5) (q (ReplayFast.packedGroup 6 0xdce83c913106e63e5a756d0dd21524c3c7a544198d72106413e8767237611cc227836503464eec1564eab8af61e84750cea70af63aa4750879e9d5315ecad849bf873e26fa753c57b14f612bc8dd8e9d1d3f15ec3d04e9d9d3a15ec2578a7b23751f6e19f87da9d3b15ec25781cf198e06143cf839f1d3a3bcc398952b278e0ee4771971b08fa041c9e084bf081e06041bb868d03f202a4be682ae9d3b15ec0e7879f198e29ec2a98e9f0e2a3a7274fc39f030a140c7359353081e12fc74f4ce78ace339cb674ea5873e18ac74f4ea1873e10142ba975917d2140c298872d1d3f1a343c24e9d8ace15fc452926d0f16535409f4e9b9f8e120a74cc387146d3a5e22c8e9388a63a3e2eb90149d1b0e9c3284e699cd24c6c4034a599d1a29645574e8d86960d145714e8b8dba452273cc5691cf134a67cc8f9d0d7a3e6a671d58709fe12bc2608ce299ab12842028cd4977334a45dc4e8999e2145c6754e87892a3872742c64101665a72741c1f724d53a067408d3d1bc21c246e64e81a6a234fc3808d349cfb12546e04e7b87522294aef88ac9cef2c8428a8b12954b2a8428a8aa49247248c7334e738ec61d8431e879e9ce32c2c588937515c939b628b8831161539ae29894369cd32bc49ba8b329cc72cd428b8b3c9cc3199c00f4e5f86ee521a72dc0c12c813956064829708c62762729c3a9027f0ecc09f4e5185e213049ef96769c9f18ac31b801e9c9b103c39685029c9712fc2804e498e521a32723c4911b591d4eb3b95f70ea64cca722d5f72ced390e4888bec9c6f062ca1c42d383ee027c1694029880a00a2692c1891a4938d624a8d549bdf1a2c94f4d8f880a0312509c921142625126c4c1df0b6618c4ab84d619ac214542028d4c9ab737146dd93751a65350e13c82a69a531c243808b7c9a4b05fc00b4ce38c0a115a66ad34f0312561a629c2a705561754a3e4bed8942251252cc33f156128fe28b8dce934312841f546f9826e05d40a582d48ce307dcacc929683d705e433881eb0b731e542dc41eb83d6384212bc39f2e8107ae33886f91b7a2c8c4d08e1307160ea41e2885f1042216c3fb885924da49c452a81cb17525564b7292c129e603a407680eb02c61c5452c87170e321a6c34e9439279e4a8c6a88c3904260d34309825704a604540f581ab14a216724d0cb2302f219c46de855d0f261dcc54b838b1aa237941d481cb09260f145d4885910b6217c2b7926d0fee1ef4a6a97090e2a268470246f99c222c8c33881cb18a519c67078dbd16460ea4338855324c232b2338c6711b7a05e45918bed0aa631ec70986f907525a4c24684911bca43d40a285171c0a157c51f46f997521be46824c7b8f2224024a6c109002d19c63388e0e922b20a41c383a504de5ce4b9e4671964619c46e98915129919c65918dbd052712544a641ed8ce207b41494c539752591c6824c5182ea0b56189800e85030b5414086928d1b1a34342801e9853159c37a470f8e1e29d25f6d61d039d2f6ea4b8da097ab2fd496048c18c7e230254ac5c70fb10d8e1d483632d75254e1c881b08df315a41c58c0082f305e470a44c58a961be4262417982f236f41c68b230ab2072c1d48beb2abe0f145d48a550b8e216442d856f17ea49c43fb92c10f1a06fc0de8e952cfe1bb42f6865301da03ac0688a9482f3383c0e78dbd02f22c8c5ea961d12a52f565ea8dbc82f3383c6de8b2302f2254e1d4895282f30a1c2a8838d02f224723ecc7d92761254e1c683c512a6216a5eacb230aa20e3448a891c910f20d44434a95826e1ecc44349538fee254a548c7f72b4529b61cd882f0b4e531252fd3e32722547252cce130e3a363a3e1c5690f862fb252bc7972c9923a631f875e8e231c44474888491071dac80947d99196220a1e7c3cf0fb123de1e788f694a30f3cb954a4d879e592a3d6c3cf0f59003e1e7800e8f6f0f3c3db47a5879e1e92441c3cf1105221e1e7888691630f3c458459d879e1672442c3cf110922be1e788ae8f670f3c3d947a9879e1ea2525c27b031928fe51f8a4387d213722a3d381097a0432070c54701c24cfc9d04a3f89ba136c1f384bb097a16cc19e82f12cf905e61e785511a0a29541d284670ace60045a588590b8e49b43c6878b0d4e1a940bc86ed24d128ee16c8bda92a753446564915892a38423c7d3b10f1e1c4229fc9530a7d1e0e0ef89148deb0ea493393e68d8b1e0c23345958dea16543624a37874a4b22515c5532591285642d8a14944f1fdc5134a2990b223e41e187552f6d289e1e783990ab259fc0d88137006e50ea50fc84d05ae32fa18ec3b524e249b418e884c9427244407488092ab1284617093589403556450097c0940b1e0cc104a01879e314492d49fb86ca32fa4fcc3cf0e06018c94d95cb120604dc0a587bf02ea3a54a0b87ec93e320f441683a3042a57d24f5c0cb020527a625c895093cf07dca6f49978b5a068a1e8d4f32ab25b94960869b07a10ebe1d78944927b189401543d181d2058c38a8996879f284c49e83d1079e548c4f2c85b1709278eb3d938500562786396876093bb0024343868113b31cb4394801e93af12e4bb049d3867a06024a5d27f29a913860c584e1018a584c4a549d1897e56524e7c2d906865e0a4dfc68d0f0924f649e8a5e93731d1c3ba41c18aea103c1ee8503038257da4d8c56b0641) (ReplayFast.packedGroup 6 0x2cda1f5c033046615ec0e7818507d61284b3d980f1c9a36221f5c0330af6073c119818507d51d4e36b86251cc10faeb3d8e4d0b6636243188a1907d61d9a119c57b039e331c2bd8033039e06143bc8553046612bc4cb857b095e10143a94233832615ec01981cf030a1de42a982332da6265e083860513d1064e2bd8193039d25de4bb85b28327064c019891b82ba54340c29503132e246a0c9c57b0326073a522c5fd0a05064e1d4838b078a00cc42d87f724b605140c98779030a573c501836f0669064e42c926d030a064cb6a84de93db12842028cc7030a511c4ca96d32b0e140cb2b84bf038a606448349e98386169c0d149a1897254aa4a8cb932e122dca47ec4b90abe0e7c532887da8f245d21b9d459055505ceb8d863f2e5d04fe6d797091a6100ce2bd81cf02e627a42bd81cf06e605cc019961d097204fc2be97330aa6391c673851b1b85218e0d2818514890dce1b9848d027e154c4ed844886e706940f48173097215d40c294a308220dcc2ba8173027e0614a518411081e12e49a980330af61e7447e857b027e1e740b984b910fa4d4c38a80330752218c33489510a362cf45438af092a32c7c4f693fc90c715d40c294a3081e12e49a987390b46154c372869b08fa039c1b28371055a4ed426e814512a2146c58f886315cd254659e81c715e121f60b9803310fa252e34588ff8abe0e7c3c2487d82e621f401948fd9de61ccc083847d0b66077c06e97110dbd21f625c93530e2a5874671457d961e146c58344499aae146c6a041738af6073c0b98033027e112459b8405030a26544d0853111fd11260b98033089223fc298895111f9112601988fd030a26820b9c57b039e154c09f80332c3a05cc224890b10b6229c2b38e630afe39b459b848d15be2c3c1d2894482e704fc0b98a591b7505ce01988fd094221f409f81730afa29641d4894a94b3145c71092a91aad252e6a78e0d26ca25120b9c405082e06d42719225030a265487185032b0e12fc0b98315120d23f609f8be3027e154cc09969290fb15ec09f879c8dab1a2c447413f8daa25dc01984b9027e408c9a987290ac616ca36ac57b039e04fc0198901006623f443e8dbb030a1b5428a8dac91fb00cc0c286d51ced21f6019813f030a1b540c28e4d0ace154cb0e819310fa15fc452926d09be1c549a98765097e18c42d946d5880a12845f496d31eb6130405582f0827f04fc81145b186b615d420284a10c7a3354bac845107ce0cf209fc0330b6229ec25c952b12ee0d6c3c88575030a23f49a994a30e2a1ca496785b329c61b544a58ae515a62bd45598567027e0b641a09336929729642b3894a8dab154c6718e470ace1b52671c5530ace5354488891310ae1f0443e857e94f71014250863d00720fa422845b18af616c40e7418f8aea1014250863d1eb61144055818e8dab15fc09f8eda8bc3499ca6a45b1806623f40c289a103d21e442bd85611cee16c436d86d514f639344d081a50aea5d64b3b85b32bee394410282ab28c6178253dc1a508ca4ea43b145b180661e4447e818513423934b0e85530ace16c47238ce90afe0ecc452916924da1a6c3c5871526a612fc0ef86e28b63064c0c2961d0aa621f4c0d869b0b62561a47ec1851c9a1d6c3189353097e16ca43ec57b121e119ca4f45b18aa623f44ed8d608327159c2a9857b10c2215c2bf890f09220e643b88de2831f518480a868928120aac9a08e9a8073128420285751342063c0839826806715ec01984b900723a7c0c98405132a073a0c9c4b90aea15ec0f481cf2aa20614a51841103260dce2af86990a95064e2bd8575039e0614a518411081e12e49a98715198e12bc53d855306e6146c70e85b10326041c23e80dd248621f491e842f08761af49088fa324822c6e024934c90fb4e4c26e45b18b4616c49bf86450d1e490c91e86bd24811a662af84610a0b037426d4473a7de1a3201cc0330af63a8401c89e9039d00e62bd81cf097215d42bd8a7b095e06149a98cc729461c5401c855306e729ec6734039807248f4217843b24223e8c2b185ac80670dcc01997ac88931fdc47d8e711cd22cd4b848af288334c6c5998af125522cf21b9c57b039e3a7420280c50aea3a84019857b198e06144ca86b108321504260848d09062c240838605190e116452c81f0846729ec11985151662210c56c423395aa210c58d41939de61ce20b8c1a72d7d00ce2bd8ea71d5611240e784050316140c39a8be909824f1c18a841709c606d466383b91de60cd408380ab08e6561c01982331e8a05c434c86470bb217542de82ab274a064c0b990ba832741e486e8193241100ce0558315082e08ec0fc81a300a60dcc019817382e601ac2824033a1d63d2c84d803321910dce1b991e688e702ac1dc8473270e114a224ceab1d4e15ec2248ea9039e2fa425f85450a8614c42028503082e06d4b4c89070e7257dc2fd8e51020e02ac0b844498af6073c6638eab1d523a9c5f485312d9615ec224869b083239f424a8d55038e387a20cce4d17d214c4b65844909821062224c1b517d215142a185310d62101420b84e32b0e57dc73f8e51020e00b4055817103e211240d180512d1e3ab41b990fb230643f4a37916686e748c4898946f241105c67a2802d0aea138c671946100a6091c756837307fa21e443e83130f9e05c404b81371e85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eee1a8927c87830d441e041b3acaa06ca7dbc8ed090d3ece1db950a9df315bc77c93169f3b156c26d4a25944a24e25a2c80116890b1693692712e9e0afc4e582c529ed2a2e1d28a8a9f0f03c47ad4f85a4e249b47add6451eb53e0e2ac9260946b15bc28343d387a60d2c4148a349eff0d44bd34f67ae120d2c9f84f658a5e14cca70461f867e0b6430f483f907e347a6e8cef3032e37427add6e52ab24b0409b80f30e3a31427aacce32cb93d3624f96009e97162c8f44f4588ca4ea2387c71d0e1d3cee23a84989e67482c2188f9884fb09f40b888f49e6355a43464f2f88da0b3a615c97918553cb607e801698430e4c61048f7826e23da794c703069a5be2792c16312f9173e57c84951b2507ce2e781f29e432ca47058f1719653c7e2b387f50fee1ffc93688a7120a53ccb8b857e9e3b034c6404f1b996a1b3c5954f0d89520cb631f86e9065a1a1c0e8875e91d30e749c282e10d0e1a04b5681d111d1292e1cd81a507720b84a6296e7061657acad78e5b03a2292a77ac27f1de9270e17083b9034a270c13d839b2bd63c3278cc37706d20c32442c7c511093c563c8953896331da403c4a4b94962c6253cc27914f13c463d487d688df07dc338846f061d3c36ad796e703a20634a254f0b9baa1c6c6be49b98dce1b8c345879c87031a1c34081d086bf0ea4bb1838d294e0c741af955683c307841c0807890630e341d488311452216c93688fb1372137a75ecebd0a4519f60a2867c9e13123c6d64f05820a1acc242940908fe0b3a780c48d07a13bfe06a83ce93f34a6c47c92712dca27e4aac4efd8fee0f4277cc4b111010f5e13c926d25821c54a79869b24e2556407496e502c6080c1eb92c50d1a562c4b9801e9def04144904ef5876e4c8a776c1051dd93bc607d80ff002d02c611180b12e6d0e0e06083829d6f041475b4eed895253da775c57f091a39de08286b329ed362608286b3095239da3fec1050d051abeba797028c4b1ff436743dd87ba59ec50c86250d5e36226d3c3b31b4d3ba60748ee582c62d42770c40504052d4625196d2854f39d4371427da886020c01294db054e07e400b4205804a1a3415682ab04fa188c102801e840749b4938857504065b94960854116a13b765d6848f173d00e620280389db7069cba94e879d0e2ca24f8c34513e10cae060832a8be74dfc2f94ae595ca193272dc3071cb5397e1cd8e5e9db30e6ca6749e38f22278a76ac7972d4502263ab8088951b1e4c5464def873e37ba768c03303d53b363958a068b9b09e4767447fa65211fa2a4c5cd0a911f4e12f87d29d930e9caec477187321dc2044c24b01113b1601e9418852b0e5414a44438496110a03cc39b00f106de3aa81b69d870e2c37a4ec181d24e0498b4ebf9bd6123c70e40858d5e1cb420780849d7b4994a414b5b80662b121e8c90b10060f42283c3b5080a15d4938926d037e06f4074816316b64ccc34d96390a0d172e2e5802a9d770cf41c24eb98fce003a75bc4a316b5228686c88a093bb27744474eb5871223c2231c025252d087e231821e8be74d242f94eb387221a5201cc63d00723d6a1c1c27907053ac60cd89ee9d5b15d474fd2cf1d3e59da548c8fb15213aae2fe84fc9047208c8ca4ea9ae36585a753c04920292a46a548a909d43123c4214e9fa59e5fca74ec075033e0faa74dd0d926260aa273fc189131d39de37386e5090a1754202840f0c9530d661a85029c9339243234e719a4a2fa2736c635003d21be07680eb0f651e0e17d886e870708b43c1812b07051e0e174822f0f0539a63828bba9cc71da42af93a69cc31754b8c4e49881617ec2814d61a292510c22c4ce786ee050c3114ce388b2114c2eb93088d73101435c464f8b46193a66ac4a12d3930d625f873887ab07dc1ea929689b3157c26d40458092011426c4c258346263c06e4af586ee09f419b8733003d203625f8af48323064440646b98aea121424193c308be1ae257ac733140d2bc631183d88d73180435c4a3da33210c47b842438efe39243b0423f847e090c51e823d1eba132c7b34a3d9eaa132c7a842438492090c87c84cb21e108fe51e8af1047e3e12578d15d0996454a572c72d0076192256fc40f0bf2596a53dcc2514f6091412590fc950f4414543824b047a45ba543d1e90482455a53dcc35227129662cf92ae85db151417649ed8b4616ac324470d8e1a200a48dc65f28550fae967933b0a050f762ba863d0942101437386e92eb21abc0ef42ed8a860bb41c14193892a34220c7c43b085e3e2a019c3eb0af6073c48d8033031e064c1ee46db873227b20c7c91b031e1b6c019491b83262c242bd81cf0326154c48d8a58932b1814be4491b880a064c73e80330ef206144ca95cf066a0bc41d0891b2bed29664bb8dac831f063c2bd947493db1c3448549778a2a36ea0c7ceab006615ec0c7933502ba1e74a81967b12ed063e755857b0066063c0c981cf07bb27b45f1418f87ba063cc0749e98abe50ca48dc69b22d1189637386e50c4a077a36dd5db2cf61d8439685b28b630e8c1d28ad0831f18f448d85b10c7a246c0c743ddacf60e6c2ba8d891c9a1abc20783dd030a06249a795f70db64b7a48dc405000e00e625094010071064e0c983eb806615ec48d81ce84670e6c761419384660fac2bd81cf006627b40c94997880a561a0c9c3eb0326) (q (ReplayFast.packedGroup 6 0x43d489b97c105ae0344066884d04ea19e446488cd106e1f9c43f84b702a11e3e2e38c470f1a1c7c3c748398736154c41c815d30223b2ca2688eb165a51a417287150e82583c55c8607132120e6284838b11b2216493684df1ff61c545308d9e801b20e400648b5878a2164284926d107f3fec57d400d8aa65e2c1d28743078a216442d926d0fee20fc566891f2abe2d2c87a97c10ace1e3426f85c7006e133c35386a50dda003241fc3a52f160f1442d87f710b249b42a98743107e557c5a585c70cda24b42b3878d09be1a9c37688e10e2120fe1d2978b078a216c3fb85531e3520e641c869511b2216c3fb951d18e120e62bd88390f3e0e2c46c885924da57bc26f4839907205e41c588d910b2216c93687f71ff6137c38a8a611b2e534464048398ace0e942bb81850716236442c885b24da1fdc26f871526e6154c964849117da378c78b8c9e8fb3194c3ec4821895a116a37dc4ad08b114de0be952887c70e9c7e543d7876e32fa1e0c0e906b90eae9b383c480f701ec2424381802a00440cc418f8702063c7994381885210d421b8f8c86073e642118f928533236c8fe42899f92005a100c3e30665049e3b48683251e03fc103400980120f5c345822b1b7e049c14c82890716072400483d7060657c4adf8b89168a080406d880486071a2c757420180120f5caf88bc70e3a2db4345839f05560ab4b058201168a2d343bc862311e2027442c83ab01d2553a144c29900120f5c09395f10512386214cc3a907ae002409393352be21a2c0e488391756296c70c8d071c0e30ec1c583c10aae0d4442c810317ce0a14938926d006e3e1a093c00907ae31ec00483d70d16049c115c3bb1bde01342548f04824f049c004894b07ad049e6df83a9024e354c41f8e06824f0f5c0048901024e14ac729800907ae252c11580cb07025754081422b80120f5c34584a9015a245c114812703920e7c15582ad026a07e41bb80e902022bc4261800907ae252c37d87151cce2e5c5e3830316f108a62d9833d1169049e004839f07ae1a2c05684a9122e2084093822905321e142988537138a0cf436882e911061bec1978268845302b448b82a91dde0984135822904561904b35802511ea05f457a482187ae00240568917039212a4345839f05560ab409a81f906ee0dc4074810115e205f419b83330e2a08ac7338af5172e28945bc48058ef2201404e8024900b03643bc8d252c2e3f84012438f815a5c7a1c0cddb1af2372429590031a7106ce1ca826f2f7e216418e81698aae0e5442c885b24e21fdcaac96e52f8206bc03180d5019e3142004ccaf02d200240d987912d46278c1ce97411c0e383c2858de6836707246df8e19175606cc144c70f1b2106ce1d3800914b638641c4839d128e381c2ab828906a230ec5088d0704de5cc4bdf81b3035e216406a80cf1f090a262b783a714b60e241e1810317ce294c764885901aa033c38a816324e249b47ad94391a0d02663598930801332bc6a981c901320a240b480090e2a1e441c089dd1b7e2eac70788051b210a266df8821071e0ea46c88e07067e0b642ab8289294920866df83a91042381a41fcf67187520860b480990f223d9c7868c3a813332bc6a981c91b7e02646c88e19107e2eaa04cc1c91c3202646df42539462039406e95f283cb03eca904099869a02646838bab1a3e3eec52989b310be30ec109882103ca1d2c12940999c3202641a68dbe81333f1404c8dbe98870d9c6214eb585ce0554a5940999d6a216404c89d71755400e16c90029f8b3f146a950198a3236ca712c5571c493f166df8e1912ba381a7ddc22313670e2c4d98baa9db3369c4854d6b826e05341e74c5182923142519ca3303612ef617b973c93c327847e28d6a976b09bcbdf95532ddd20e674181f7046608a413d846286070bbc29581c9070e2e245b68bb5144620e41814b45978e2d347dd8bbc944b2f1c42a8bbc938f02b431f95348fd349c43f4908c91d3271c1e141b390b2216c42687f710520b5c0d9488f8f2223a2427c7910703223c1c087608faf02b4a05416987ae1f5c6df8e171c360e3476c856f168a36440b48d5307361bd4b248d071c1e213c5124169968a36442b7828702d236fa5a2cdbf168a354c1cd82e1226e28525a2cdbf071a40646838a7918760d2c5a250198ade36fc1c686f482d30b6419f83a7071a296c0898a4f1d92216442d816924e2213451380bd037d3b666df83a71c2e386c7e58cae87af0f5c3ebc1c917550f5e6df8e170ade0e2c37a8d070fae32bc3fe8d912c92383c1eb884f867e0d146a9900718750f5e6c896491c1e15bc37a83d71a0d1f5e2b7838b0dea0e9c8da885924e249b40de81bf29e6058c031869d24da4b0438a8d070ade044c15f8d911ff60c7470782710aea03dc9b993170fae381c258884f0aae2202169c101002d054e16981531db1404e3b1901198665e62724ce490c993d9e1c58f66a00f1de416943d78aea0e7c1d489b30786216498b84bf07ad07ee31c81fb04d5400e1c894810e0a4aca7fecb4d068a2e227fbc8db23a1315e04e801693c35ddc1a68c568487278412142d384f20b4a7f0c1012ebd0c0e0a7830288c7054c0ac801686071c1418142d385a6118a7e9c34d2f353f2e2ac88ba9f9309eca6d4fc586a2300a75cceb902a107660eb81d91099305e3818393182d) (ReplayFast.packedGroup 6 0x33a44d98169136e0c2e1ce82e1018a1cc452496e7061611fc3b149b798c20e9c8da885913760ae466c49b3874e1424b248cdb145a051487a4169874e154c6878c65138246d442c82b902d126464f992589263341448fc5091a05245e1d48b6b16c25af47fd48f791a606fa2bed27113122492240c4810aa200345b385690afa272467883a7071a575c92c81bf11c2234c478c7f7142923861c68a6a91a7018c47b81ae8afb0034240902316ce15a4288851b0a2e33a41d395d7037a06fc0b180e90afa05744928cf48afb343c5a88cf6857315a49388f1324b206fc0818be702ca0ae2240c57d09023412442c00d2045215e8e191b48afb34344f4857c8e5f062c39a83390c16140a2becd030a2e342a15dd5f1111d0ae601b83ce82f733cc8da8c6a801b05ec0068ce88433086415d417b82f60034699417b839205ea14aca851ff635ea0bdc00d02f62c2415c855314ee377c2888ed105290ae615c8b0f0e5e061458785170afa27bc58542b985723b442d3c5111b850ae61d982b903d6169c38a8a611e15169e2b3878b121614443fb951d19350ae61d98779030a215c15c83b9105e0cd42d380a92f910ae615c848d110a35cc46989ef1c8d234e6e68c9329065a5ca8e4885898e3a145f148578af6215c442879d116b27a4458cdc30a2e36ea442d61722a235cc10a8c1c90af06141dc882f163a606215cc5670aa64b0cbcb8c9b0e3a31f20bdc00d02f60ae401981eb14da2c241d9855314ee35ec3928e7d2f2d0ae658482958766159c2a98a77193209bca8e92c305721fd424684911af649b46da8ffb128a07aa0bdc00d052a00cc0f58695073605740bd944d2a06573cc08836f05ca12844e946958a1236ea14ac00d161232441d9856704de54749618695052a1fd4246863d0cd249b4af4892e8d2b159c72392c285730ecc170882f14c23b1c074871504261e2c93d82b8801b072400644b7868e349a13ac1391109057e1cd883a801b057c56b815f001a09d476884818a22342a13ac36318c1057e13a815f15d109d6006815f1aae09d425b415f8902057c0068b290a22145c0f589e916411206240815f001a215c1d28ed10a223b442b28e870d29215e76893350af314442848e0a8903057c00684810af2154c93185b18a2e32aa2bcc857090315e41c588d910b61fdc790855307160e944f4953902ba5b8c0f5856508724b242d8848d000e1b342878b2d09ba37ac220848090af27a4397c51103d5173e65d8515194d16c69318cca82bf00340af85b11da2144459445b19656154c1d28831071a0f1442d87f70aa60f1cbe042758a223b420afc00d02be3b440c983a50aa215941c68439050e0e6c13a41938a2238820afc3a5071600340af8551032605e42b285110872498c3c74193874a057c1c583c510b249b40c28551074a159c3c6872f10621a6c2468491132e556a0afc3a507160f1442d87f702be05e4288951d1999057e0c283a507160f14430885710b249b42b3878d0d36154c2bf848d0922265c9318ca8801b064c56b800d02be064c2d88ed10aca0e2c2e786f515dd173e006815f032616c476886d50a122baa2d8d5f113860e2c76885650dea3b445808ffb122614243e08b3115160574af18aba8327057c768800d0b9e333c2b295f11386064c2a983a911c20ea42d88ce08b9f3b442b283a511c23b442e78d550daa14246a745cf9da257c44e1838b0aa6247446c96b10b9d057e0af88b110fe2b5a458c29302bf00340af88b115ba2b3c3c889e32a7207ac2848ad89163057c0068ae9164e0e2c447879113c654e40f583a5116916c6392979682bf00340af85b106c631722d8c5b103d622c4634951d0fee229c2b28553032615fa458c7912d46527c1d485650d2b0e2c51545b18aa6278c4588c6882bf00340af84b78aa6498c638415f874a154c87a9263028a057c0f5850f19621e44b518c9e82bf280c171836f061e06140d1804706690036006815f096e3b4457488d3140a334a25bc00d02be12dc5608af3159e115494497be896f00340af84b719a6530462e44b78d2a30a20afc4b714da23c40af85b11bed057e1c685511da2159424a815f0afe19a4ad088a691e312dc7688b2b14da15944698ce507462382469c56511a523862a9838b0871234e24a838b0aa628da25bc87f140a12dc570487f871630a241cd26d15090036006883919a621fc62e8ed10e861e3e1d4878e90ff003441c8cd30aa222c4567483990fe234c56e883915c1234e43f8a6d00663b44466c39b0af62334690879f19c220ec7fd86db1a2523361d487e71a1923261cd8a9112163fec2878cd690ff21fc56e8d2118d21544458c3a924c121fe56b84b707521f9e2b385512abe2d2cc10872f0b8e2164248926d0f1a137c32987150bda1bb4354946911a626dc45844b786c631aa006c00d1da212dc3f3472b8e564fba3f3c743050e0e946ac878f8aa214243c744b7801a12dc3f3839b00663b442bd879f10761424598483ba89a23ac3b3876105ca20ea3f3c4b7001a1f9c41cced1188e143c38a8725149651a457b478f871a15941e2955f16961e3c42c47e79da20e941c587e724ce137a3f3c7150e4a298458244b7801a3b44019839b050e12dc13a8e1e8f1f49b43c744b787360a1c41c827588ce216c3fb8551074a15941c685092abe2d2c2e3886110b2))) (q (ReplayFast.packedGroup 6 0xb946de8ba914aa154c27d8e150e7e32b41cd8a9129b91cfe1c58569074a5efcbb1885b0ee249c43fb88f724b113ee52a95f10f2254e465681b31c090f760b1892485cb0a240f580f102d200345d48dbd1c260ec41c582e51c2a28a428b92711c0a49640ae851b02c624946f242e58a2e381428d95390e7e3792144c0f102d2003417287c313c61de44648823137613ec25488cd13ce0f7400380a3013a201414448cd8716154c1d2973107a2496c47d85e7119a201c2678cab06be3632466ccb50366383227dd81102ba18f405784ad124a51a427d845890472f5c41148c98ace278c5d897b90f860e9446484a906c22e9c36d89450a2a2e7a464c033154649845ab47c393c62e44bda8dc50ace1f0c1cc84a907a21fdc47d81af250a0d84458c4cf1b751f0e1d88b0927c61f0c4048e431c8d0c2e3878d9e85cb0b941858169076203c41c588b113ae51b245aca29196522c62b48169071630041d897ad0952284c41dc83b0a2e14546f5483b9c16146c6f148238ad20e2c6008b2116b624b40d9430b91620b940b48dc30616120628d8480861715a40198b0914be3242172c00d05ca208c18597b910622eba411c30b17611c361cc870c8e4314543b88ba481e303c470880f103d605a40068ba91b7a0ec41c58a8121ea0f14247814510b215f46f2468d8ad207ac6a284551b6202bc1ea40f1801a05a40788dc1175a408c1c585530ad21de41d28a0d1022216442d848d24e21fdc0df925901d2058cb0c841121ea06c40a280cb0346028c00b8f1929b519c693884719312068a078c16910fe03c21b0c439302104062b48ec281e303c40b4800d172215ec1b084712f6a1e7c346840509461ae405784590202190ca9e8823183911c61b089e908e219c4346cf09108519c620284a30d7202bc229810101fa5184231830e86c319c4bda83608ce327a4238836186c22c221eac8f9120649c43df81bd2cbe59fa1b0c4950f8503c60b4836107aa36f41d885690aa60e2c87a83c510b2216c93887f7037e4964be080f101e604dc01b8671098e05443f18a550f4919c633885171c2519c65378eb88bc759f434643d582d20d8444283d50bc619c439087e70a3638723f3c4391bd11c861c583b10e231c447208a6b1c5d1c462b485170a3638c46f98a2924e206fc77492588ce30ec42b4855307162a0487a83c5091e216442d92710fee06fc92c97c101d203c40798163026e00dc5a8867102a21f8c51787a48ce3145c3b88e028bc7370c28b851b1b7612066d68439897215d420284a3015e114c1f48e7108c203f424143d586c2221445a83d51c3a27a428b8e0887ab05a41d8856913d20e2c54083c5091e216493881bf24b203a40b18b511d7e145c6f14361801a2ea40068169110a0d845c88bad074a43d421c83d50a362eba1eac4b92f720e2c1e2885b0fee5f0406590f5028a2ec445d8a8916ae2e7c29983d5080a128c0578f5488735ee4bd4955f099e2e9a1b0c00d06172ebc4f48517174d0b960068b9084fb26ccb5d4169999e00862408169136e0e6c67483a900422384185827d05ca0d84170944d1a1e2a4448588031ac50d861cd876f0af6337454888c91216516c73942e59376336213ec2e511c20e6c3b7857b0f3e09f441d8a051a2509f61cd8cd905c2062cad7827c861705a44db8ce9075200842b4839b1522242c401885b24b23c0c49c42e591c215a41c6839b0aa21dbc01982e50d760c2c1b082e1289a14fc56c436180663b444668ad08617592476842e58af61e7c41d830a84fb1cc4b978a492e36031477182971cd6190cb09836106e209f2010c00d090205a44db8ce907520e341cd85510e86250c2b3843916d20574b08944d165a540c0fb88eb06ee0b945b0979d27fa29cc01083210cd2194c2e388590d36199c936801f09be178c390871088730e3421c86db0ee2142428a84df00422dac5b287150ef2234401286712e365e7221cc567071a154454d84390fce2dba185c30b15b126de0b48551090200342bd89b719d20e9c4e196112a1a4c7c4e48877139a408a4e4c76f0f3e321c29e8c5f117633f24e1c9b7090205a467483a7138627244f98a2518c6343c6b39762944b1204284851519f202bc31e86db25821c54003876493e715444dd8a7f18c60d7c66d49c9890205a44db89c319d20e9c4e489f3142b14240f549c993922b624f9c9c319d20e9c2b4851513922b5436d8bec93931aec3f349c399d215441d388e1138526de006848102d215445b18b55075222ec5b789c9136e2da44e9d6112a1a4c7c43b89cd8fae02b499c9532939315445b18b5511762dbc3f38a9a9387318c45d8d12936f1dc4b5d430b8872344a0b4c481001a22140b4830b1a1926ce15c88589323154c1d38569114a26dc453493187160e9c8f7430b87362d9c185815d289a157cc0882e51d4a2494a8b8762922f1c549ad430b96ce33a449885532b9e57c41858d0907160e9c2b48113122e22944538e7b24e21fdc2f389b319b5245e2bf848d091e33d405784052c023a3c22c4169910a00340b48d0d2a1a584498f80ad2a66058c4f48947122e5fdc1d38990922f2d8c48b8b5482f718f437d4169801a12045b3888502d2345c2a9811302f526ee39888772e3505ee67983a7139a15a40bd885910b626de93887f7136743d492c81bf1ad65f020b4c5530226) (q (ReplayFast.packedGroup 6 0xe245ab82270b621c841c482b913c61e4429e96a30efe328a15cc2270e420e2415986810dee0e9c1c5877f057232123bfc5092c92320a37dc3a70ad215ec45288a724e21fdc0de925b02c605140d181cf015a26ea37bcc930a123252340c553044e1c841c48c910a7e24c437b868119111bde2a9838b0a7e16c41c482b303ae1fd442c925b2fea05141a2830f0ad215fc24694610d0232e45658be10a2a02b495e8ca48d0315a42bf848d091e2d6c77b8c9e8b630e242d88cb28c13326c2888c94871318241c48227073a292c3c886fb0efe1d9c2fd863f0d96282cb56460980fe0e242a983950c120ea434086f7174e14245d447c3976e14245df46f787520e547ec8b9f10b2159c48e926d091a2512340c515176e159c24792c88c130e2427dc07f17210f2e2888ba8871313ec113839d0712278c44787910df61dfc47086810ece18fc37b96ac87130e241e583a7072a089c3e186091b3a0b841db8cbf28d918261ca839d0ad21da43a7925902c6270c41d86091b191f0e3e183ca87130f2c27d822705661f8c4f1888f0f225a8c28485150712360a3f1c3cb044e145c3e1839d0ed228946ca47c3872a0acc0eb88592d491d7e45385e713210f2e6dd822709f60f2c4f18a608df70e743c887810a621dfc3af9595127913ee27d82b305de173c15986fa8e430e743b4870d939228b21c4c3a707120ae6a3681d78aa614fc1d382b903ae0c7237dc53f0aa60e9c1c485692d7643d442c885b029a052493887f724b206fc02586d98bce0f3a304c0af1392068a2e7c53f0aa60e9c2b496bb21ea216442d92710fee49640df804b00c604dc06a80cf02a203dc3ea87e289f736ec6e085150ad21b645848a610c1236b21e5c5171b8509f61db8a36844f089c13e807f16ad0ebe05783ca84fb089c6558a5b044e09f41d784fb074e15ec36d870d0ee2145c28a92592fea058c2e792c10e2a0c6ca1c8e7318fd173e2b485cf17da1f0a27dc57b1586324c36d870d0a2e4b044e596e519361c540b1943918fa551464a8503052e39ccb0994e0875f09f411383af14fe281465c43d78e2a39ca1d7c27d0732089c52d8553056632644cd8c931e3e13ec38681b1029a0524515430b87321fdc47d9625035d09f61138a5b0aa632f464e89ad159a15a41598991020a15fc2848515091a330c4908ca8844f089c52d807f04fa0c2c55597a91776142428a8bc30e222e92185c27d044e296c03f8ba70a12145418583af07ae2e3c390982087af02bc3888567172a0ea436d878d0d36001c47143cb880a58221d7c517075e2e6a185c3af153d09f6113807f1762089c03f827d119a24143e08fd9172509f603f8a5b044e142428a827d2f1e0f2c1858b8f0e423f621e5cb95075f1dc47ec430b815e59ec75b84a3080a0f2cb00427d8a12145c5548aa7154a2c8c2b38a550db6203c54e848d075d089e03f83d70616089c706807f14b60f5c18582270aa60acc2848515138623241d386fb1bfa291c52a827d1b151bee70a80af0c7a1bec4108a5528c209ac96282bd188123266eb8db90e2318f405784050df5089e2a982271b760e9cbb1835f057e3632346d35b1cce232496042278a12145436d870d0ee2408c8da8dad1b7a02bc31e86fb1042295420694612dca272c1358163044d0c2e1eb83950d1a28fc1d387111c66146c1858df52ada23a41a88c4a8e23145c710468d8aa61a346dd83a72ec60d7c41882bf1b391a3628b8771236a370a1ebc56914b6154c15983d70d1a373c53e83a7236a216442d90f524e21fdc92c81bf009604dc77f468d8ad20acc28a8dc5074e46d442c885b21ea49c43fb8145029a052492c81bf0096058c1e781a3127602bc5234609820a29aa1ebc71105de0e5430483d725220f8c47c8903142e49c43df8a5e87af372c1d383d72ec518262b485090c1229bc94883e3101e23ec24683d1076a1a32537c7710e1a14542848a6f236a374a537c10514aa370492c816316a20d7c6c343d786be0f5c6cd46098a122c8c3048b2694c31a546de471193861c440828e210a2e144428d8df514d6389a51fca3f1bc11c463888a612f211c461ca810514de0e9c1f1871094df2f8c535c4a3124129861f18a611c5e142471c4a618a2e14447114a5fadca234caac43cb88b2175c1e543d785c20f5a52dc113138529563988e36949701fcbc74a3784466062515d6e5079e55623e1ca2b1981173e2e785170f8526de4db8604945714242888cba944b0b844e4830c942721bc13b4a0d85c25b824f9d2c5046e17fc22c4227a58a089c11b49c985c253644e4846293cf601c32549c983523bd24e1c57b00fe073a213c3ad1ae501fe0e495b901c601fc77d81092bf2109a03fd25d1e3201fa003c57b000e1e7a4ddc30f041b011c106942f11c21d8a4dbc0e3021126ce7fd8d72935742ec27691d2926f1acc77646098ad2115440788fb1e0113ee2a8839909f5130e9628b16844f182428140a584d209ac112812b014a09a400b89ab044e1b4c261959490db30ac4bc893710d9262687184eb2449029605297ec92870e542a981ae8c5f18bc31d801e91ef30d427f48b784f20e6c45b48e18b46167c3a048d1ac92367a466cbb708aa2d62464d69711a5208e321826a900b587c6e547c38a36328227dcf1f035d0b960518c5685132f347508ba481e300340b480f10512) (ReplayFast.packedGroup 6 0x42c427591a281cb4384275922280ff039403f80ff0326159c1138c9319d6547496183b30fea1234248926d128a36ba113c3631955064e07f800d072201fc2a980e503922b645638b0b07665efc137861f0ace216442d8f35104e2bec936848d05ae0ee44a28ee3166d03fe663807f80fe03946dd407f8aa603940e4838b03d6159407f800d00fe0ea41b180a518c6320c46c81830772216487a8f3522e649b40a28491020e137c0d18ca10e2a14dc302407f81fe00341c580e503922b641d48ac72f7e09bc03f8859109a060c1dc882f105a0f0207fc0e5000e03fc1b18c73014a56e464140ff81ca07240038aeb014a56e457d40e58392153c07f856703265c243fa87f724da229c284857f0a2a123407281eb030a089c7238405128a140c72983b30e623a22113cad3160e0ecc4a24193942a331c00640ff81fe00340a783a921e903fe0e4850901c903ee1d48a8e81cb331c0f540a59ff64994527407f95f63b6441f4021870228c497180e4800f154c07f80fb000e0bbc052807f01e2003401082910326274c284822683270bbc03f80f10042003400380fb0522143c052857b0f3e064c3d88761190e1c545c78c4705110a4600382ef014a01fc078800d0a1e142414887911e2a5a8c5d0429185de01fc078850901f6001c2b284e3001a008413a96112dc642840f1866905ae2ed43068b9884eb2e4c43f87c2844f143c0c98b9317422eec623863d29d5064e27185090f862eec46686730d460ecc1cb859481f703ec003c5530522089c18a80ff05de01fc07885090a1e008413781930762159414e83610b6211543bb86750cda0b8c0c9829d05de01fc01083b1014a03c42b280070f621a1c0b181bd26b6260c40187230e3e179c13a8826800f372c6d796a3015e001a1b0c2ef00fe03c401083b10aca0d84bdf885924e249b462a81bc86c30bbc03f80f10a1e064c05284e3291a36e43d880af000e321a113c29103260294177807f01e200841c480ff13a61424113838b06c10e26177807f01e200840c982910a1202942bd879f053a0d843d88c8730210d8611388d105c75efc94c86088523064c177807f00420294078856509c600342bd850f0a120b8c1c4838b052215ec6508cbd134a0d821c4c2ef00fe03c4284850f032602942bd8c9d1336323c1cc836187ae1a32171c57b0f3e0b8c1c583610f62321c65486c519490d8637a8cb885c71bdc6478c870f610ae64fd959e85231ec443b89cd039d064e2a980a505de01fc07881931e2a1e44b51827d8a12143c6f1419385de01fc07880210326142413e8947145a0514bd587f50fee49b442d97bf100909f60c9839505de01fc07880210a1209bc07f83b10aca09f4b0887b12dc61a1c0f1866902c606f44018829052109f62b282272f7e216493693e71c11089eb248d7483270294177807f01e2143c28481931e2a1e44b518ca083270bbc03f80f10a12159427180210326251c37b8ec31971064e64880ff014a0bbc03f80f10aca138c00686fb0afe12343bf87b121421a1cc0880ad05c60664321808108b103fe177807f1109029607f82ef00fe00340528bae81ff154c177807f01e2144407f80210762089c0c983971b865efc42c81d90e7d03fe177807f004203fc07896e30cd2089c2d38bb503c65842113c2ef00fe0e2407840ff85de01fc2bc80f081f70bbc03f800d16ad0296177807f0a2203c203fc227014a1ec40ae8b2d1d9601fc2bd80fb1386604464394e10f3d03ee3d8815d128e27a40e78a030d0e03ecbff40a5814a01fc5d7822701fe09f4052807f079503fe052807f01fe0f2c5d740ff814a01fc5d7822709720ae407f89c3014a01fc1b08b8314ea216c5d88f6515110d861b082b901fe029403f857b0f46154caf08b8d17160ea445d4361857203fc2a980a500fe2d7c4188b5c8573029403f8baf00fe029407f8227128e27a41c585111d7a2e1a07fc4fb014b089c4e180a50f621a1c0b198110c86245c3b140fb82ba3c6407f8225295e0b2c1b7944c814b089c4e184270d02089c4e180a501f61ec2052c2270f6214f4213838b0aa60e9c4e183610ad2089c26382ef015a02944d482b90b621dd43aa8c8b2c92330229ec4271386089c13e853d0d031ec41d387e30d0d09f613e87b08a7b0d844e182ef044e109c2b483a713d214f492c81630d0e154c26386811dd51a1e05695328a7b0e2c9388859116a14f2213c227084e1ec22d8c8f9120649c43df85b0884f109cbf140a581f602b43b4839d2a725b8c85086cd0dae1a1c39d836f03ca0292213c553044e270c05680fb19220d842b489e91b8a109c6e1851b072a0f543ba87550ea2462c3208dac85730ae466146818aa60e2c1d38569114a229c45692710fee1f0492c81bf0d025fd4666835117c91a061d3856908e2234c51489a686c30d843d882268c1315441d385692ec611c45e845b1837a11c693881bf03b2234a1b0c227138605742bd80ad06c21a0407d86090b6211c23f1c163300a49622d8c3a72d7619c442c4471874e16c423840fb85c2088c16194d92ed6005c07d827f1d9d18262b486090346058c3f1880f11f249c40de83ad1aee14446be480f88aa37023f1cdd70a223782390cdd702da35fa340c7a12a7116c693888592bae14f66668a7519190d864e18361044d0e262888cb285731444666422780fe)))) (q (q (ReplayFast.packedGroup 6 0x35ca129c4a9000e15ecb248d73109e143c6d680af2c1218f47398409004e4094a6f93f903af452460e418785a208bc36940d58046012c00581d7030e10e420b83a90d76131c0898253063a03546598511195903562a997bf150243d442c885b093649c43fb888b24b25f043f2813701aa09c40a8431d815e12a4003863d1042582481284070812537c11a968d1781094e2b380af000e05a4682885507ae342c1a5863d10422fbc81294de830f10e405784a900fe0ea40038b6716ea2d5c5d497bf0c3e215487a885b17062ebc0a28915030e18f4b0480cb080e0d8411a91491691075e02580230016094c00381d7063a112413887c919650c761c584a90aa6075c003831d04e25cc464f97c10a1e032c656836113ae2f0442c85c4863b154c4ea8c711a821cfc2878d5913ba35420ebc16918c233d40eb8cd9063a146c685431d9862143c68242538046002c0f2c07f000e2d9c5cf8b7516ae143c30f851b17522e0c6188bae8047012c00580070af60c7405784ad026a1acc21c967d270227141298013004607944b5836f1cee1904a2782a728121e7439d85ca863b012c005857b0952026435984852702271447a808306b650ac230869904a61e741b08d88816339ec2bf404b81623704025831d01620e56648855319d21a8c542884326ae242c78481630fee24a44a142dda70217cc999404b8162370418e80b1001632442a982b30ad2044c1ca857f1e1254646de96491ae60b7405785531286012c0a280cb124a061c0848a4302fa005a205ca5110e10e5645292712dca229c3fb8553072a250c02580d5026e0f2e93883b503b228aa0c3c18703450a7673f829c863b02c4080c07f172102c60808cb1063a02c408080071a1209c46aa410181620c74080838b0ad21bd46304101863a02c41c591b515022164246848f24e249b46b1856902021ae437a8d048203040467a40b1863a002c1e580b087bb3b240b18bf0816302c41ee82b30366364c708818b2e6a1f9c20b851b09c238721eec0071aa902c600385110a1e35542b48de91c3a2a0c6c980b107ae0d2c61e43d787160f721e5c31d0016131c1e583d70816131c1e5840d087232b2206ca81091e327a205c4c70796143c288838b0ad2327c6599649190202c45ec834b07bb3b242768a5287af001c63843cb8716154c15983a70ad2044c2e791b521ea216442d814b028e49c43fb9259037e1b64be0431d80fe0c745d6807f16ae01fc1c4885910722d9a18ec07f175a002c03f800716ea154c1c38b57075201fc45d90f51762051418e8a6517510c762af87690aca143c9648b9f091a136c59684dd0a7215141f384988017002c18e8dba875f0a9c1b0431d80160ebc1e58553000e142418e87f70ad2229c2bf848d07a236f21e5c55300fe001c5b98b9312a24aa428b87f7173a2e6c45387910a122e542b3857f091a14545c780af0c7a5824410972f0816103481294df168e08dc12343af801601fc6dd8553000e142418e87f50fee229c5c885690afe12341d783d11ba50ebe24685691e12141c530431d87960f5a16ec7f505b749c493680fb92ca5b92005c49107ba002c29e800718e614542848517095231bc63a83af18f1002e07d84df04e2340c08982db074e382c00588590ca10b6e0eb838b074e36344e388e9069630da138c1d70716154c1d385692f7e5cc442c90f5036249c493681d90296051c0679259037e1e2c27680f305aa4eba0ebc61f0365002e159838b0aa61aec1d3856924e249b492c878b09da075c328851b10c2002cbd741d7874e15a493881bf24b20acc35d827083670e2c52781d710b103ee0038d4f000e145428480fb05b627540d942db8aa615a42bf86bb091a0e2c2a981131a82002c05787f51465002e1c5927103ae002a138d26d00c61e343c585ed04e2213416d831d05ba1c9a138c27104e61602005c3a70ad2496400581be85b70c7442682db02e90f76248855309f60f7429ec4df19550f76248855307ba38242a984df09f50f7627d83a7236a216454090f524e2123c0a2814f24b20f746f144fb800e31c42b4800710ae15fc6aa91b5091e21646a78d4124e2142492c8ee51aa1137e1d386c68017018c24d88890faa1fac005449180fe001c5ba8ba72e121fdc42d8fd916ad11561d490f5029e2edc43f8b68884f0f2c64983d7ae1231b21e5c9431b76053c6994389af7e2d9a1b1c00716e90a9ea6f863f054d0cb63c8832c86c302b409a42e382c2069c9a342d78aa622a2113c57b121e2caa03fc227039201fc0d281eb0aee061425c9373131e331c4f7829d001a0b5c17184911c8e0d8c64f42e38aa61c542b3857f15725e5c45383b31ca623ec679873129fe370a16bc07f044e07240f581a5097215dc0c29373131e0a742a98cc7001a27bc38a82d70e622ca458488310a362c7a16bc5671ca62be43c589130f82293c584429d89721a64731422780fe001c113829d05ae12446388c9f192202941488c8085af0724562429d872a0a74a8e83630fea20b493689b303060ee4adc882f19d203a41d9826f06ba213214ec1c900fe001c5748b09014a2be40c183b91d6a0cd40ad81a30a1e02ac5894291830620bc75a8107021603744ca4227844e154c0038c710722247464842278aca089a144cb0910aa2ca2113d2c30aa607244c08b0883272c440528b0481ff) (q (ReplayFast.packedGroup 6 0x1fe0138dc3035a02bc2a7802700fe365419089fd067e355a03fc00b035a128c07b80af020a04d406d80d9004e153c13c83b7059608b400b817d00fe14f469e407f801606b425180f7015e041409a80cb0a9e154cbe088010fe9009e00580f7024e054c03f81ad09460414a7b869b0736009c115832d0a9e0f2c9ab890b02c64a9c5a88720824f009c03f822b065a153c0d680af09460e24093432d8a9e002c07b81ad015e154c1d384e113fa0d1c1a8832d02a630545028c188797520c6b9432d906234ba03fc0270a9e002c07b8279035a02bc1db8a79014e01fc196817d06c61234256432d89f6154c3578a3e80ff154c1d384e113fa0d444188c08804f002c07b8279073e06b4057857b0a2e15e411587a100fe049cb44968b02a6128c08294f72612009a093c54f01ee06b405784a3020a049c490832c824f0e9c25b89fc80ff15e428b854f0ad2002c07b81270d0603a403f838b074e0f2c0df45178a9e06b4057851709c236ec2bcc00b073e15ec2af894b0f421e022a7c1c90a9e2eba053c39b04f201e406089bd014d12b60828135059608b401243b18946041409a83a913d508ae00580f7035a15ec15340f781ee370c11583b1095914f66e697092f2228d43fa44ad81ee342a115c0f704550f761c888a72e9222b207bc4ad035a0f7407b81690a2214f41d8c3b1035a02bc1c583c521ea21640a2867087bb03dc0e48511084e2dd207bc54f035a03dc1d8851707ba144422443dd8ad20e441ee44499b7610e46de40f78af215a41c8855302260e9c1a684491d92144408180e90172058c03190f516a203dc0a5814713823c422bcc51719d610e42888cec89c30e9c270454f8392145c5d381ad0392144421c8ba88a7b34dc21c84fa8a73372c21c8dd287bb02bc1a683dc8a3707245bd887f16e5141e2138d328713002c28883892a3258041e88a3f28c22a4a1c4cdd714360e2227dc5171a6913861a689fc889315a41d38fd286430eb41d38d7c845707245d741ad845637ac0d6822b001611240e48de9064213842a98d810e1e1c7478490da89c3002c0e4832103d20edc53c88012c4e2164117822d040e519c6d68d1f1a810c862a984fb0ffa0c82224c22b035a159c2248cff1b6e3b0c7004449845606b46f485530a22109c2b38d41072233d442186f51e110d8e2b3855312ad08ae2b3800b04560acc0d685530226146c1b1848f0afe229445388ad24e21fdc3e0844921b620042708f132fea49b40059271139620046ea820313ae4b146e690072e1234f2270d6e50aa635f44ff8a008893154c0e4969317350d8e00581c90ace154c6ef8bcb07160d8c75f857e86c7229473d88011b55096e2af887d09b508ae0d681130a36072475f84490ace154c2bf88a70fee22941c8822b12a6172401b814706c620446ef422b97962e6c37a8b70835b06b412d822b1bd6002c13c8fb30aa6072419084e10a0e1c3ca41871d141236e436d83990d19141e6c588311ae113862a981c909c20c82115c00b04b61a2c11544fb971e2ce45c0425b835a072412d8deb0aa61444213832109c234c44188d4c89c314442708db914120e22270c553106237b2190cb8f10622e9212dc1ad039237ac28884271a82002c5cf85110722145c12d8ebd069a36045298de3130e379212dc94b1b5d06b600585530af60724254832104f21acc04c81052a1626e4242938106de0d941db86e111ea10449629613026a009412d80cb02fe4dec1dd81430cd2051474881ad260a5e52190c449064212a428d857b0f3a370c2a984e10d361b943348e211a164b4cbad44e1838e3882190c3210893143c213844886430724254851b175e0ed419083d10a1e384a190c39100161a2c1cf84a90aa61fdc4a985c901960ab4155826d104e0bcc6e1856707220bbc005857b064227f434d859313710a9e05784a90d6604149688135076e39dca238641054e26e21d7c3b71cee537c0fb83ae895b144421342d381b20b4a185c5590615126e1db9508872b18c41ca449981b622da078c4e301e112460b48cd089030a1c005442785de03c206cc0d91f91070639681c0881b08ec6b043d7834a39421e5c56f0e9d0e56368875284870e7c12141f3807a07ca1c4d48513f10d8e42183ca86c3225488242cda4e20ed4aac8a131099094e05781e58c7a2082080c6590d5220d446b404b8c7a5022011c859149d002e166800b01d20794011810502020d841298101001603a40f2804b06c315a400384270fea49c41da81be82030794080432d9a7a144469b407f9a6a145c69e402383ca3704005807f03ca008c082839517210c762b485531cf215fc1d888a70fee0b460b4970919d50b3603f902284e3062c4cb41e580fe15ec0e7838b001603a4bcf807f16ae01fc00582cd020a0d8c1d482d104e20c7442c885b24da1fdcb848ba7175e07942b3885517da2ea218ed7bf0ca22dc2168c3a916ce5efc5d890f510b62ef448c427180fe12a41b1827110b61fdcb848b67174e369c4278b8284e35efc2e28271065a2d02166c07f16ae01fc0058105071221649368b67150a2eb2138ca4f2f7e2d820bec17d1d690356a79869b0599008e6488b910ad22c2473e92c2801701fc2bd81cf01aa002c011804b9b8614442408dbc8047002c02580d500460404129cc910952001c6998ce904a636f461883d11b4e) (ReplayFast.packedGroup 6 0x49c440080fa81ef008c6e2800b00fe1ff405884c70046049c05340b18016009c03f81ad020a036413c8023014e15a42a980f102a615fc45288a706c6200493889d706ca4a9cbea407f82d203dc03f8023014e02c46e2815f0fea23e4b3f88b1250902c607b807f015e009c0f2863d02f65184203840929be08d405841698016009c63d80f700fe008c053815f0fea36ec28497090a0d057e9368ee105b653cc6e986a319d903ee29c95451af503de03f8023004e002c07b80fb1b89049e22496491ae503ee05380270af639cc38a935b2582058c485853b124903de25180d9015e0e7c8ba86d50d0a057c0ad815501ba0b4c20484852c661162058c0270fae008c0eb407f80fe008c05380b101f6138c21380f7091a0f4447d8d5a81ef15d41da85690aa615fc18e9169114a229c074869b262e1fdc9c082d10952210c07b40fb80fe008c53040b1814e0ed40118569004e154c005839f18f603c42bf979722d202c445287150d3615d4101931724e24f040e08411097e0812078cf091b8102c6005802718f601fc01180a70ad2154c2bf88a5114e49c493687f72dca0b4407880b1052a374a058c0a70aa6008c07d84a91b8101fe01180a700fe3c242b485530afe229493889d701e25b9203fc0231b82009c0538023016260442b48553024e01fc2ba84b913ae3a7c3fa881f114a23e43eb857f1b5a33a460e8d731b8a34cc21b8435042a0d0450e8254824f30c403f40fb876a15a42bf8e7922d22294074869b2fba29a2058c5690aa6002c47e86d5076a02c4784857f114a49c40de80f18ad2154c2bf88a524da53d486d84ed19d902c66da850f1ba5008e053802301e204141d3838b0aa603ec058812702d2281428a8dec82d3281470641278016009c0d681271c12002c01381e109be3552058c0b100161ff408282b301b215a42a9811302d215fc2848515091a37946c08bf303661044115826c8163002c3fe8127071615a42a98de31b1a123c05841278016009c0d68e090016009c0d68105056603642b485530226137c09381690afe12345f98411045614546a4422b89321de400b4169874e0e2c3af41279b26592470840f18046029c08283a70716154c07880fb815e128c6fd813481e3002c01381ad020a09e406c85690aa6054cc088169024e08b4485880310b615fc92c97f5091a058c50283d1258253cc07d8d650e2a0c6c34d80f11b424f3c16241699c3e2a042478dec80470e2c053856904b6008c0b4822b140a1bd4686422b9c3e382428492a9084e35520b4c0a700462a0412d83a707160a3c1c5856904ea37a470f98210a1e21644eb8e1080472a0424680270016008c11580af0c7a05ec0b4840d080a30dc2848c388457008c540825b045609b413e842684db353c28a8d408457002c26f8e0d1bc66084214885b2dfe2a4ca3091848047002c01380d9004602bc0bd840901ba2494a8b946880472a0412d8027302212340118d591a82049c28783d11aa1008e1158ded0a1e385461889d70046365a12dc3a70716009c0058a8118f6096c136828fa1ea0f140a2857d10b109b61c5856904ea09b421385090a1e37ca13ac48f0dea33d2136c26d0a2a3822136cdf309be350212dc02700162a042468c7b073e0e9c1c5856922ea157c87a83c5028a216426d92711dbe0b72116c8a70fee496c452927124b223ec1d3838b0ad2154c1ee9285099e11c20b4c1fb10464af40fc901482bf0e7c8ba855f09ba136c1f484bd05a60b72053c1c9014e2e420a9c279073e05a42af91751d36037412d8f3108261adcafb40a782be029c1168553015e0414251813501965f043ff89050fee216c00582790392054c5d8975b174e4aa4334850916ea49aca3096011751054e2a980af00161ff41d88b83149e0d145ba8153169108b62b380a70016009c0d681c91dba0b5a0d6c10504f212a4a8586b3075d057e2b3857b0016009c053822d020a07242a981ad015e128c21c813501965f043fb885b114e15fc136879f17623a44643827502be2dd213ac2750d7e071a13ac5c5169d09b62a980af020a128c09a80cb2f821fd4936800b004e0e7c3fe917507520a8c41194f70d3624ba0d6c00b04f2154cc088edd0afe229c45687f7024e1f0492d814502d206b2116c10509520264359835b054e5f72053c1c917220724053822d16ce2e9c3b88466845b029c0e4822d04da10e413a8565175109d60e480a7045a2d9c1c586f5175909b62a981271dba227a116c567004e002c0e483a901b208ac05781e50c7a05ec1f383e9080e10242d9801705d605f414792cf0e2a1f5c116826d041e5a345a1426d87365132116d36529a908ae1d4838b024e56a2078c7f511f25bf492d40a78392029c1158b6708aa146c21380f10a1209d2115c00b0392009c63d8bb0814f07241158bb10716002c2af83a9014e56ec25180af0aa65f0492d80cb028a04d426e84db07d212f416940a783920ea42a99811014e159c1168edd0afd08b6005838b114a229c45687f70f82496c1e1814505e605a4136884c8457002c01386d5176106b60d68b7e824f002c3fb8a93024e496a0d6c00b0392293c5c68a790b8a2d4a0b4c39f1d361372093d0d92a6103de6da85151b95029e28d816880ff36b42878dbc804f154c00581ad015e03dc2a780270946041409a80cb00fe029c19095971b85))) (q (ReplayFast.packedGroup 6 0x31da203c00715d90fa60038d3887cf001c6b643dd800e2b221ecc007195d0f460038c968797001c65b43c1800e31321d8c00718050ebe0038b4c8713001c6094383800e308a1bfc00718890d8e0038c2e869f001c24e4343800e125a1a0c00716750cb60038d1a864b001c6774323800e347218ec0071c510c060038da485eb001c71d42f3800e2f22175c0071bfd0b5e0038de68587001c6a3429f800e33ea132c3b50ade25044858803258206f438a8f2483f315bc4a441db8496091487c40dfa2fa44d411e91f2806700cc2e682c3021900ce477803301be088c0fc82ab280617540548264824b1a24afd40338b9a00cc14f822304c202fe05f81252e75037e35988ee818f0ea42e140338b9a02fc4778279076e0b5c01982a912e601340ed80df018e3bc2019c6690d12025401942d791de17341118279020a02fca4a975126625cec1ec81f928061754132401b803611841bf42d38baa500a168c55d0f261632165c76b0eda007a162c1f10ec1064e3ce8192856b001c5868aff067e2bb2153c07708290a660038d06852b001c70b4293a316461420e91868433176412f864881e70a240d940d78ab20e34bfa81032df20ac442c885b0dfe1c1c335882d03b21fdcb3f814702960bdc42680bb01ae1f443d287a7115e03cc3508218832b001c5d540d5800e23a406a834b032a2f7a147c007255237c2144c007039a002470d81c9039a001c7078933175509f6a3d978484eb001c70c426d800e002470d425b800e354a12ac007039a0022128c00718ee33249ba8cb6846b08d45bb870116fd08d63818e68845f001c6ed90191b9108b60038ddb1a721c146e4422b800e0a62113cf6b2312046c7e742178232405a10ac007192e5da469c42059ed6461421691888407001c4f08ddb1a720d3c611407ba59e01ec96c41e583ca312c3818bfe83cb1c043828c0883af2ee45e741c78ea21d548c541b3800e36fa0c9c0071fed06060038c3a82d30ea4a55415f8752266207dc00704a103de1a18a2280df105c04b4023874a5554ae6400d870e002e2b68c00800f0034005800703ca587407b83a900de0e2c19280f700460a4c005800703ca29b46c9402381ee0e2c1d4806f064a002c003802303ca29b457c40f7840a154c005800703ca29b403785651cfa15fc452926d1365002e01180fb0016064c07b800d1a6614fcb0e8b7481f703ec2a880f7090201bc0af8d3b10621e3a0afc19301ee0a4c69940fb81ee064c0b4806f0aca154c0af80f71c6a15fc452926d01f63fec0c0419381ee2ba20b4cd6f052634fa07dc00b001a03ecadc816881f70e7c00683b724da09e496084f30e2a03ea0afc0f702be2bac69a82931ab906066918ae3052634b20b4c0f716e9057e284806e81ef008c005800d02d203dcb0e902281ef154c037800d02be029429f82931b2656e407b415f8aa601bc2b2800d1cfa15fc452926d05b6057c4d9416980de00342bd8b092b7a029457c415fab7203dc5c840fb845e11cc8ba40f781f6276a019c279076e220c0ed8279076e220c956822f0706077c154400d80de03dc01981e5001a33a40528cd90a1e0a4467a40f780de00cc48f406f8046057a019c169022612040058ed10066154453b81d702d200cc2a88a7703ca0034089800b1da2144428483b31b8637046dd850f1b5a18f414889b31ae6242c486872505b25bfc42080f706463074109956a8067044c0058ed109020ecc2b381e5001a00cc1c386f50366215442c885b10c21f0493687f70f1a1e2c28786a70d4a1c7c2a98e9909da13a427290f512a6548c0ec814b028e033408b811b106a21443d68887119e2314435806f0b2244b415a8217104e188417b82f50ba500ce089800b1da22ab46e080330a22371436a8dc28067044c01941698046154c0058ed10766159c0f2800d0326080c0b48205014a08541ee857f0a1e12340e393650d361e2c57c87150772060c0be8181067223040ad944303461fbc1a593aa842b008c00582891da108160118b0882d3008c00581691da1080e0f2800d0726008c2b38b090dea2c9a0c9c02300163b442a985110ace07940068203040a085411686d5032620bc0c1817d0456042c083857f01ba089c30281a2845b008c0058ed10a2208144a58b3c84570e1c1d991ee842b2c4436a8b0e840b008c0058ed1201a31ec2848b348407008c0058ed10ace07940068b09070e1bd40528b01105e042c0838509166205f406e97c905e2012426e41e58046408a0ebc3b30a22119c623878f10b61c7c39184e5038e548c35281c191f61fdc1cc8e95250a555c2f380cd0b8e221a0d9c38711b105ee277845d110105a62848b20806700cc34a81ea806700cc005415f9da2002a0a9c5ff067104fe1e0882e824f09bc31240fb892a2eb2053c39105de078c3fc9531014d03de1a08a3a81e30e1cb6c40b1825203d2053c3010b9102661b3897080ff1acc04c81052fb9009e3348bb48047002c03f810501b202c40118027015e128c09a80db14c23494b694027801601fc01381ad004603c407b8027001601fc05385690aa615fc452926d24e206b413c83b52f2e0d8c4e58715202503de05385690aa6008c005802700fe06b4078857f114e1fdc0588977027d02c6005807f0046029c0138553098e04140d680b1015e128c09a80cb01ee0e6474a87f51e3e) (q (ReplayFast.packedGroup 6 0x5c2494c80f0865b473442c430b8ae60b42181c303086e10d42108f9486070c0c21d842524390bd63f791e4856313a427590e8852b457412080de84db15744df416d8ec203e43b34023a8b25bac1f8400d852a073414a800d1aaa37041588e1105ea008c6c981cb04da2eb2011c295164e0ac470882f51b820cb414a800d1aaa008c1a28c3d07461dcc70f85592a8a15b40b6880313061fdc0a286cf2bc632c217acdc11c3a00346aa838b075215aca55871b12260c743e0834706a25aec46c8d93187a32c46848b1900650ac659382951b820ac470e832d001a35541c5870f0ade364c600818b05c23424a1c908d0e2a30f41a8831c85632c9c14a800d1aaa008c05d8d93068a30f41d187731c3e15649308cb103962eb478987f508dd00361778dc11aaa0a540e68295164e0c2c708833303962eb41d383631c3a008c1a58c3d001a3824b8487f524e25734ab08d0901d20ac42e682f4801b0dcc0068d0886e70a54158879304ae0bd21b1c30b10aa3842199cd93067e008c199430b852a0cb41858e1d069a0e1c1d383bf10b2216c3fb970913ae3822185c023067e02ec6c942f599620e2c14a811301a6038c01181cb06962eb461e82950f261574011823510061fdcb9681aa846b088c1db82352dc90ac61d48e1f0ab249840118cb1069600cc61e426d87160a541da87731c3e031e13683c481770a540e58bad017635543b98e1f05ea370205dc18b052a15c439893731c1229240e58bad2e121fd493895591b820a540e58bad069630f41118d0901de0dca011c2950616355405d8e1f0aba072c3c98bad1b820e9c011836b0561008e06380231b25031e14a8e1103962eb41858d5506c65e2470440239b820c2c6aa8387052a02ec70f81cb175a38440e68b27004634241d387930aba031c158ce092e121fdc42d8f472d9632c2063c295074e1e4cba082572f0a0d9c65886691e8e034c1e988590fd230f205dcdc1061635541d483930786216c47d93751c1221649388a63052a15640638be72df20ac44a08037028e0bdc7088289104e072c2b58b2701760a2c32b8bad27c60b32185c2950ee6387c6e08359061638241b18d93039609b45d6430b861656d21b1cdc106c60a541c78373839a2c9a1b1c37d1aaa0d8c5d68373150638421bec29507460e2c6068e1106fa4f121c7c29507460cfc1a28d55187a05743b98e1f2bc615649308cb086fb49c414a954506590dce14a836b04ca387a1b5ca8d033629921b1c1cb05290cce6c98e1d052a0cb43878dc0865b072c5d642c5858a1d9a18ec3a92a0d0c069b2878b0bda1564c008beb0e0e1f6217ac26d304106360c69529002d0ae68e5977d23890ab6979837284db0b8442c82b910b508d60b1833306ce1e020fcc49f03f1081e3ca8b3e83f7062c35841dfad8a22720ebc75709e506ee11a81d682572d5c3398bb0812b024c095837d06d60254334955c835b1c7424041938f6a0b7a06dc1b302fe036c13a417f81f6143a06dc34d04b503662eb85db0dd1035617095c28147001c28a81b307520e2c63381b3000e036c0e482f30326072400380db05e60e9c1f380d90512028c06a84a909720bac73f8163031605fc012849d026a293c07495c08327001c1f38391074e4f3423940db81b20a240518007035a064c14481ad071a156406a84a90392036417581630316349429d852b01b60f0c09a885910b603a493888fb0376201c233870308a906b61c682890aea035425481c901b206b41d4808503be12e461882ad1d3e0bac1b181631a4a14fc06d83c3026a216407492710376147c23889f1075d077e06a84a90512001c2b0820703920ea41c685b303be18c4371869b11ce1c54398878912261f042b2953f0a7e0ab40fd42078aea03643b58729097e5d649e08e7f05ca009410393df0269035606a80f304da001c28d841d065a0e946aa8f2905ea072422480d90b024aa40a2831d087230c41568301034626744508d2484db09b42ac81c9032a044c14381b304b60ea42c080d705fa557a1b1c0d9015a30b469282ea81ab0a5408281c9050e001c08981950366145412d838b076a035c9b2833f01aa137a175c4b918490a7e213829f06c6567425642c38ab2305a147c2eb051e0b0a156c0d901470b940518d250982028c04e81a1025a53f4673859306ce0e3c156459386ce59622c8c57d03661606136857f91e259fa2bec1c90329159629d84710786293c2b28eaf08cd0fd6226804907e915ee3ab85388af30a3427c41f5899e07d497f85068ad3133c7624567885e219495b85088013194c54a4007800e00222b2c0071ff9157e003897e8aa7001c46d4551800e19da087c007021d153e00389b482ef001c0bb453f800e5bda29ec0072b1d14ae003852a8a77001cac14539800e21a2293c00713ed14960038afe8a43001c56d451f800e2db228dc0071c79145e0038e3e8a2b001c70d4511800e2c32287c00716491426003851e8a0f001c29044fb800e1492279c0070a4d13960038cde89c3001c69544df800e3642256c0071b09128e0038d78893b001c6d44499800e2cba24bc0071c0d12560038d98891f001c6e44485800e3442240c0071c5511ce0038e2c88e3001c5c44467800e2de222ec007172d11560038bc68893001c5e2442d800e3772213c0071b6510760038dd88827001c6ed440d800e) (ReplayFast.packedGroup 6 0x31ec2878f5f01c609a412d8fbf042a3f3c1a5818084a31e443b3416b84a2327a005c3e30ab215b41d3838d2bfe0f146fc8beb2abe216442d866b24e207643fb81bd1d2a05ac0b380b9006e003c51387b30f5a002c13b8851104e214c37982f70f890aa64c983f084f71b8c0064231a08a0914463420f8716555c33495e3273e0514a478e5e84171e542d442099aae3a041d38e0b2e121fdc42d975c835b355415a8e410e1238ba0b0c38d072e0f42026c1b3070e096a014c34103020d0400683350a2a03ec08982090d1601341558def041600a2026c53f0d160e7ca4a9751009a0eec154823104f65cec662404d8a7e1a2c1cf87f9009a083cbbd88ff0b46167c3c881610e7241648c99185232213440d6420981f6044c0c0825b01c609a41ec874d283e3d7c104976c835b06b424a434186824bdc19a4341866a003428a801d06ba03ec1a0435d81f61e440874341adda043a19ac5150667001c287432d803a073a191c0fb00710bc683086c320c50a5ea4b8daa83cb079414b8c5a85d7168c2d242dda826441a15ac7030e0a38c214fd1bd0d7e46fa14ec55d000d0a5e3b781e518921c246034293801a31043398bd8851f00740f5425181a62c4a121c5fd2a2108be981980c838b07144b6422d8be24fb2102c0d31921071652e8053132506962ad93a6831b18a473641858b16561a0bbc3a907660c920b9c76f0aa6572a07bc4912e12121200ec1cb0039039e2ab8de28177355c19f8d94805713342b3401d81ce05cc0d0801d01ee04740738173020e00ac26e80bb0322181411740f7831a039e0d9811d003a072406d8cc701ce12440c2817681cf06cc07383a1105e00740e48cc7030a03dc19184e5139e121207bc38b01b60f0c07b885b29ce125207bc38b0786216442d80f70fee06920c2c1b3003a072406d802b0972137426b81450a9a2f9a0b9c18502e6068a0c6c173023a00ac00e8cc7031a12441918d1f09ba216ca738484834b5c24240418d823a00740e480db00560e941c583c310b61fdc26e805082ef0e941c581438786216c3fb8051828601420b9c1c50216041c00e811d01ba05dc0b980ba82ef007408e81c901b6041c08580dd01d2331c0c28173064a0fa4116848f26e25c243fa882d06b905ce00e81c9020e042c06e80db028a2f9c0a1c557092d047607d80f18392143a05dc3e90946123c4e7841280a30e2c0d7825b029e125a015c01d030a1bac015840517d2140c2988543097e0f5c41789071c8900ae00e81850dd615dc015882f07e24dcc32783f280570614083802b05d6017a015c1850dd60bc4260967701d200740e481cb01b6021c0d08fb529fa0d9c1bb85ad0366176c2ef83f110c64cc4157850f06b2217c3f0811d1e3a145439b83d8803b331c015801d0176072c15a80fb0a7e06942af805101e23aa4014c1b30532567426f401d830a331c0e582b501f602ec00e81a50056157c028805f0051014625c829c805300ac0e58185198e072415a80fb0176007425782d70052014412181b304b60cfc26f4051856a072c015855f0ed205dc66381850eb639ac9a993c107ae0cd416e83650f0900a666381850176004405483eb03460144130401d93de02cc321802928c2007205dc2b5039600ac0c28cc707723bcc398971b018a363c083810b08da063437580a905ae28f41028493017500ae0e582b501f60614663802b07723bcc39881732e3630c40628d8f020e042c23687910c7e063414786eb0152063a015c1cb056a06147268cc70aee00ac9b987290286158c2d980fb0366096c26f83d90c3e0a620a1c185005627bc0e582d70396331c0c2802b13de07a42bb93730eb612e47568e7f0392050c86c86eb07e60944b1580b484d3034c1ec425185d6006c0d1414389ba06840c78e8b04d2060201cc3e9091e4aa4216401d834600741f582672d1a14fc078402b80720614015805f8f56017c1f8402b839600ac3c88561007207a415a80fb051e06140d282510a82118414b8e7f2cee1d6cbde846501ce063c121836f034214fc0a180a9002d09460e5802b0f22158466382b501f6394c01c81e9051e061472681c90aee06942a584bf052616cc00f833d01c63acc0d983c510b6217c47d87e104a20a7c1b187630cc218fc7af853f2d850a7e15a81cb030a15dc0d2875b275225e414f958701d257b2149c1cb00561e442b0803903d20ad407d828f030a15dc0d286310ec64ea4436829f07ae02a429f8292853f120c1b68e448487090c8eb843523b1090e217842923d100ae01c81cb056a03ec0c28e4d198e06943b3863f0c624c0c754853f059600ac2b0876113b2117c9d4829f0b364612015c1cb056a1d9c31f80fb0a7e061472681c90ec2090c39480e31ebe00acb6183d8856b072c0e48cc706660cb415a80398c7a00e43b3432d998e07240e5833302e630c44af87910932101c9548340856b072c0e48cc70a220e2c29081850aee14941b9849926e6604438a8407056a293c16c832c86e7331c0e481cb06661484288837313c61e44203861f12020f721b9c1cb0392155c6638511071614841a092a9080e0dcc0a281af0fee53721b9c779030a068c1878047066a0dbc1b2830c86c70a5c3b183950ec10cce288838b0a420ea40c28b270d460f1442c926d105a1e2438a85031ba24b3c18f852481e30e0c1c483b106fe))))) (q (q (q (ReplayFast.packedGroup 6 0x109406a42b188460352156c42101a90a8e20f80d48543106c06a429f88760352142c43501a909ee30b80d48463184406a402585620092116c5eb0461089ea3182ac83af10ec0eb40b1826602c203fc4a900fd0196032822c842f1b2c16942118bae0fd20ffc29d17b9070e3b982d682bb0e6446941558ab20d7a0a0c2cb0b5d04ae4b083cf0509038621480d481a71ca472540c989525022061c4eb09d242e2041d0af09da46b2012d0d509da48aa010c12b175900660698c60800b01542ef808321b216b421e80c300424b3c0028135202a00640be80248033008481285df00aa405400283ff08fe1a1c0e693390ec6406c13a400580424b3c061800500aa4ca486c843d0c16020c23f85df0a1e15cc064901501c2121c2a0865f003e0ba42308a0726720cbc00c829b042103863718155164d0326002850f0ae6177c02a83f701824ca486c8021259e030c1ff860b010611fc80a80e10cca198ca9284bd002e03240a0832b01c50506ad381fe81c3007c25d93ea8043030c00280c100aa4ca486c843d07fe177c2d6822302824054070865d0042143c1fb85731e7500862ef8055202a072409a8e7505461a1c0ae869714ca0082070c5df00aa436421e80c302820ffc2d680e1026a39d41518405087a16b409a81c9202a088c010953281c3015486c843d000a050423f850f0ae6070c15180e08387030cb6480050a1e177c02a83f7202a020c00b84bd0a09050606085df00aa11fc86c81c30b5a085c108822707ee15cc0a081a304f611d4171427ba65216b40d1857308ea13520a0c0c10bbe015423f932921b20ffc11181c3042e084411383f70396020c0a04227800a065a10bc0c10bbe015499485ad07fe4364002847f0186088c0e182c7058210f4a1f8e5b0346085c0e48135080a008210bd3290106143c1fb81cb0283101423c8475028206620e1c43d0dc600340aad33d04f60a7a061d46101820154994815505b6177c2d681a3018201549948155000a020c23f81c301864f7c25c84bd03320cc43b181ffa0362ca2061c0550106030c08292ce82ab00142ad850f020a0154002855b0a1e020c96780c382fa3cb2002c0c100aa4ca486c843d0bbe16b408980051e7a405406181ff27b64f7a061c0c3010601542ef901501824ca430585ad21b210f408980051e7a0554967817d0c4612ec269801f08fa068cac582a10651055699482c90a8e07fc0d18155021907fe0e192bb27bd030e2ef8055202a16b486c843d07fe00141138f3d082e08ec23f90252a6603ec1fb80c3059205742a384da81870bbc26392cf26720c5480d83531092225c2794097a1be13b491d400580aa00140899330800b025c00281130182015499485df0b5a51840d197cf0186135204bc0550bbe16b486c843d08fe085c00281ff012e11e413dd33d0d821b0c8e34217a03e3dcc08c91b083ff39d4a99956e812f11e413d400587fe01542ef85ad21b210f410b8417047611fc0028f711ee61d5c80a84c709e6225c46286210d761b043618f771eea19741518692800b0ffc02a85df0b5a436421e8217082e08ec23f80052362407402d819b20be4f943e592eb03fe075a002c3ff00aa177c2d690d9087a085c20b823b08fe046480f819b0eae3fe40189015098e13cc4498899112e1f943e788c5012e188400286c302a221cc8104217a312085c7b542db89a64f7a0a7cc1f029e2fe20c7c18f08b6035216bc00702fd0a7614e855d02fd0b3603b8465034a105212bca552e35065e051850e82d7116418180d481cf028c0bf40d581aa36b206bd6ff01ad03561a080e701aa0ea42ac9261193d039e0b58dec81ab05ac6f680e71a820e341d483c5071a035442d87f711f63a54aab80cb0cd2095c2b78c01286a33d2073c28701ce0bdc1d482d7059a4aa49b2819705b629046f98ba30ade2f54a79826503d61c7c18042db85ae0ea41668f291bd60e1c3cb83ab05890b360b582cd032e2e92166c16b01aa0e1c1d4856f1802340413c82cd1b020edcba78da2859b05ac17b82d7067e2a0c5278e2503d621646278df481ab035417b816b163e039c59383a905ae4aa47948b15117e37aa06ac2f705ae03540e58aa081ab03546c082d705ee2b9c0b58b1f071a039c593870f294e37acaab87970cd20b1475783451569035617b8ae7073605ac58f838d075203520b5c0e71bd216e416b40e787520b5c0cb834107160f1451782db173e216442d856f2c8e49c493680e711f61e343c59277037a49840b597c1035e1a7c34e80ed01d637b40688137059a555c3db86f10cde16721a0cb1305ef073416b42df8ade0ed4938926d2dca1e2c35581630e2a25f40f542db8fee279212bcb9f032f072c16b40e785ae044c93685290ab2155c6f68de301ce53546f587150e361c740f58d810ae212e44be9317032e2e7a0b5c85b0fee044cbe0816b295a003406680d10d9e0e2c0d78a2f10b249b40738deb295607ac031801d173d018e936927107165564b7292c129e6591c3878063026e1c5c34e86f90f660b7c16640e783960ea41c587730f26039c12b95bb1a825c246f140e787520e2c3c9855d01ce5e14a3d84b9039a07ac1e2885905b62e7a073c3a9071607340b583c52532039a15dc53122b50ad62b8896884ef2c84128c0d31955039e07381b0842b1dbc35d8955000e00a415d82510c7e) (q (ReplayFast.packedGroup 6 0xa847b642dd871e0bdc1c142cda17613ac8d742b78bb61a3c26c8ea681cf06cc0738274852f15c49388ec12ab1039607284ed09d2434a135c2f920f901c6038816a849f1accb2841d7acd6448a0e8cf39053e3fba0b7cfeb05623fba09acfa905ee3e42099cfa905623e5a08ccfe505ee3fba080c4cf0eaa4ba2048c4130a1a123a037c57300de4da4807406f9f8e4c72030c71b052d017640e8898806b00d416980e11ed900d67b880d5233100be1ef800381623d3c048908b21fe01841358003062a0c5c87692c50265000e0588f4f21fe0184883824f053e09ac048908b00ba000c037802f093e0602017c0912116018488390ff0f8e4a0482290ed01623d3c14f87cb25d60d7c275910304d6510c96281d7098e093c3e688c506520404882818f0d860b74884847d0d6a176cab7813503a23cf455e400381623d3c87f8061220e093c14f809121160174001802f006a3efc880825909d6440c21e9105056e075c263956f22121b0c19488bd118623143f58fff0f9a05bc1aa83532a960e1c08c95fe856f017414f825909ce093c44888990fd61f3c425816f2a960d541a981192efd09669e4835e820302c47a790ff00c2441c127829f0122422c02e910f1f720c6c1af889111321fac3e78175000601ba030c0b11e9e0964821810101623d3c0309103087e0fec8804259816258fc048c0b11e9e024488080d5006a096413b40f5899a09da048c0f5220e02c47a785d7056e0b3416982c1220a440c9da846d01023efc802884709c6024498187cb098e4bac28342b781ea441c0588f4f056e08ec0588f4f05a60b04047910522064dac25284a90a1d0b3607a910701623d3c15bc43f0267018488140f581623d3c14f860f01ea440422b818f02660adc97888c50f9a02c47a7843300b611b480242b78162306a099c60f0162063c7a7829f08ae17941e940f581623d3c14f860f221a170407a9103087a020487f826b049e04cc87689f3066206763b18c3e826702c47a7829f0bd6107cb1740f5816201847a740b1826603d42209103089a441c2f480b121fe1d5c0ce40f587be03d212cc4cd083903d688080b102660adc88180f5033b067412c8878833b02c4197813281eb04cc0ce9101056e114488185f721da09740cf83dd2da603d215bc133088e441c0d090430af643fa12cd2eb06bd02c627180b104b109de1a192b706b9096687f819d09c603d4882813307d6440c223844108fa441c880910b05ba1d5c2f2842b2ef23efa0cec133089e111422591072206440487f857b20860964099844f220e43fc3ab844b2202111488185e90af6410c0ce908b06be01ac1ff425989d6067484541338266440c158910705421224880413384b23a8c1fe910508d6442c09984a508da4014116910105ee441ca0885fd09c609dc32286490e8608ec12e90ed00ca206497585070996443213bc3fd220a1194751813304b208b488082f7220e50440d284a70baa443426582b700863efc1558276856f3a8c12c83fd220a04cc116910105ee441c88684cb08ca50440d2846d200a129c235910b00ee02d47e0863921da0b3c87f82b70eaa3452116c049059904ce1fe9105026608b488383fd220a0e8c257422d80ee08b420a84e307fa4414235910b05ee440402494412212443435e8751001a12a427880b5098e08ec28392ed080508b61fe910508d6442c2fe86070c16441c88790ed05ee067c3a591012116510488485bf0d7a08b487f42cd87e613c42cf82cc87fb0384142910115fa441a1f5c4eb033e422a1efc41721fd018616083fd00c208ec1ef841a865717a43a8840080c343fc886806107d6422c275875506be2244980832a87d7066c030c061208600c403787cb25d6443426783ea865701840cd908b09d60caa210c2bb0e15107e46287cd273a10760cd90428837018420d90fe880f1d5c203441b865621e4975835f082f1d5488644078bd210061af83ffa24e0d021fed10f1a9615421fdd10d07eb132c99792b706850fae1a1875521fd0f7e275908b25b634621eec5ef0bee442c48490ec87a711ac88543a38dba4442080c29f01aa441c46a910081cf018c08083d309be039c1d183ea87a704041e9850f07ba0f7c1f5cf2904b50f7e03183df00c604041e9850f07360f747bf88eb092d0f7eb37818087bb0e9c2be43d382265b340bf825a8203018c3a1851504aa143c2a7851505ae096c68f885b0fee252c0284063970a2164031926d02d232b41e983d9003a0b7c5ab4063970a32ac1e98ac507b2155c1c5899f10b2216c93687f702d25f040d78cad01a203342b8806303962d5a031d26d02d215bc60092c129e6018c77c871902010f5e16f885887a707341ec43cfa49e491c360925285eb1ab427582f487870bec6ab43bb85b608c436443b3932607921d8c1a9034e18121d5c30104622af21d2c04905510e860248f9d07e10e5e0709212872b0d8415685f4871f466c15091a487070ac48cb437f950e0df614280e123350dce91982a124350dbe20b861886db105c30e4363882e14221afc41709f50d7620b83de8687105c2794341882e1002197c41707f50cae20b83fc8653105c3104303882e0d0a06ac43101a90c0630a80d485ef10bc06a408f811e0352046c08d01a90ba628c80d485b7124c06a42d3886e0352164c51301a90b1e28580d48583) (ReplayFast.packedGroup 6 0x54c322410385a60ab40708f88812307943ca8091020505de26792e882ab08240dd4151823a1b5c10f818c8257477c10891d482071e7400381ce81af193403392aa819f033c791829f1cad033e16982851cb1031e0e680ce804f2c240bb8aa30ade0e2c06b8ae90a1e031c595839d03862ca43878af902060d4455b894714222c8456b85570dea5cc40d78b27028a1e54a56940f25962b140f18026820705dc55180d715d2031c59581c316521c3c57c856f07160e9c496850f063a49f4a9f97930e2a2c8c42c927124da0b7c590855717ce040c0a680b91c6e3d6c56b40c782ee2a8c2b7838b074e24b4287855902a22ca40638af92c922c8c0c18265164e2c840aa8be702063b240a681490255055606b8ae902ee2a8c0638af902aa2b141c594a70ab20d147898ab70fea083a0c1c50f0f2e0b14b768345156d031e1c5817715460e9c06b80c715d105460bb8aa3074e035c574870f03062be41a88ab7142259bc56b81511589060e0bb8aa3074e143cbd3893907ae2c8206bcb0901ae060c4ae8b208307143c06b817715462c241eb8e8c81af05dc06b8b2b16122ca410a850f0f262a8c0c195ef14a5060e0bb8aa30ade2c2459383870dea2b5c1a5833f156e2be44ef815f1589035e59481771546143c1da8b0901ae2c9c3cb936525821c541628765069618fc55b40d7961205dc55180d707c62b1206bcb0902ee2a8c1da8393050e035cad4417fa1ba13b491941778396143a09fcab1155e2af4a428abe824f065407b84de821f2924101879d2329042e1da83a908b9041e08380e105ee46c2083d199050a466a07bc1c901ee05fc00e810e81cf534407340f7820e03dc10a80510365041e0e4817f009a143c07b82152b7209a428a817703060ee42ac8e950fea1fdc416885b30420c941e8813f024d03deadc800d01ee07240d9817f134201340f5856b0dea0a6207bc3b9012200340e4850f030605fcadc882f020e042c074801d03d603dc14781a3028a06cc14c9607092d0a3e043812105b602cc30282e7040103de3ee87df24da1fdcb0f80f6828715ac1d485e0812303c408986bb012200a40bf81cf02860fa4270982110b249b400e8ffb03d5050e28780910d7600a43b783230d76024401481cf25521254052828e8123073c17a814301220a3a0a1c17f009a56f417a80db02ee050a17ad5bd02fe143c10a83430aae0bd41f4849124c60144206434388e6123c242855924c601441e542f5ab7a05dc0bf804d2e121fdc42d83c50a1e08541914295852a446a08ec11d00ce3ef2061cf59005e08f47b540838186020a10dc387072610b20dbd2ed06dd04ee16d800c80cf06dc2ea91cb071e0bd40db85d90bae18ec31c823b04360f4c1ee802f027646bc151880b00ce0974940930122a2228c1a191d287bb0bd431c81b7071e18ec2eb85d9043617642eb802f204e0a8c3488e6106ba3f721e9c1b70bae468210dc46d08d6086c12e83a3a3420c6606a8f7a843708ec4fa91a122a20f4c8e785f100ca0e8c10d93dd063240c21e9c81725fa04ee017813b23a10d0e2cf85a327164e241a143a38be201949f49000871f06dc8ca42f5836e0bd48dd4383a5625712186c2c71c1506de18682f50bb2175c2ea86350c721e843cd876f0b1608ec88291eb241a06dc91f430d8706162c31c86350f36175c1c185d905ea4414186863904761dbc13681cd01c60d747f881b71fc90e0e31a86390f410c3617a86350c7618e41c18799061a46221c1c2f50b1646221aec28d00c50d568eb80d51f010d3e8d082a1235d010602083e4868701b4aa3433d867a3e2c1609200867b03541508f92861b001c25742f585ea18d400642f585ea1dbc2ea86350c720c3407387a328e50c360e6830c80c7018c648430d85ea18ec2ec863905b62c241868b2116525844b668ae8861b0ba459442f58c760b6c19a863b05b618e40e68b090bae17545948b2b0aba26fc0ff8ac515d23f6442d87f72e1221545908a5d03d50a7627e875b02d50a462ab8dba8503162c0c7409b8bb6026c140428b8352005a0cbc56f032d09be91a82b1243d01860308bda832f0d1c38e950680c7018c659413982724c0c06c41938e62062c73541398ab60cb206cc0d924220b4c7c840d981c203547d14037806e073406c411d8da2193206cc0370ab6062c2c3805f006a033e17081a1061a0d94c0c8975061d00de0bf818b006e01663988e6a806f01643bc80370a6612a420880cf285603f417284631319033e01b829d0f3a062c29780cf26e61582067c4a9053a1ccc19e80d92a1a158202cc18b12b500de14e803701460cba01bc29d0f3d003e0bf80fb0a2a0ea4177838b006e3f2cbb1800d001e5cfa01bc05107b1003e25481d90ab20c543fb88fb2cfe3a549428777028a00dc067828d05160644017884d101a04e437788250f8a219c444800f0a920d3c02c91991026177c07e8eba80a3064c08e851503920ea400e81eb0716060c1e2885b04b61fdc62396ff00a21c5414883388327064c0ca83a905320edc0cb838b0abe1acc96883c501d2262a0c9c1950a2a12ac0cb4151af7e09bc42d83990fee23ec413967f1d2a4a14a4580370272054437e81928523007414888f505e90cbe2d0853d239500160b58005031d0a8e8d091af05463dea194c16b0b1604ce09982c11f2e0a7c916431b8582))) (q (ReplayFast.packedGroup 6 0x12028d0c909d6479a026c64d00ce1912025c64900761d82007c00f0636465a002c00500e1002601780091989003e18d80d51edd002611e82491eb10016002804b00120144007850f2e3603ca025c04b0012143c00784a900a2013431886b3020a4e047668384809b0024287804d0191012e004850f001e0134254804b00fd013600280090a1e24dc02f86692aae23e402682bf032900160078009000a143a007c1b3001e0024144850e801f0024199879d00a20024007850e800b12a4056800480a3002403d805f0a1e028c0b081b300a201340ca8275032e137a04cc8f300224f62042c2c1245d01ee03880090a1e12a4042807b000b502ca6f863f000901ee04280090a1e12a403d89372c2a026404e861b2d1a18f416980c2813b01341d783892c920f0204cc0090a1e12a40518085263e094c01a40858012143c051807b015a060449b84a92c2a02bc06d80090a1e02b4106407b8012143c0388711095202142ba80a30132027403d92cf20164ccc74f409d8012143c25487d70302027406d9319263e041a06dc02f057a122406d80e11166462206dd185014b08f48a1409d806a436406182d30c35026638884a9126e1acc1ad80ad0c7e08bc0c740718012143c05183330375017e004833480a3042c026c00901e100a60cf8bb3188500260d981130012036c02686bb25ee03dc014835910b61fdc07340098366044c9f9807100a2017c02686bb00520e341d480fb0a7e0efc42d88fb0fee0854089809902f2029462389b10e461c7c29394d12aae00249424099803a065202fc0f725ed01460d983a90366013410a86bb00e2086c0288029062a017c2b795ad18020a62028c04d042a01c410d81b30c7e1aec2ac9261078a557c5f5885910b61c1c41e81d90fee1d8cb3f8e9507b21c540a580cd00a2137c3fb967f028e3084510889b0cae01a433c88cb0f59024e8c482fb236d013602681b280e303ec12d404d8abe044c16b804d25ee0ea41e2885924da06d400e81eb1ff6049a02fc2f301ee1272022c5db1d4d00e61e48e94806f13043854021980e316c9548c48803318cc36b86d1043e0502007c007015e062c0d18145039a27bc007400783160074003809d008a008c2529311006e054c01c805f0032089c8e282f723410066988848d026216848e591c51fba2394010829f2ece006202fc4a50b0e4c443be804700b30e7ca5c404783d204c416e841108ca024c9d4901b078e3f5c17b8fd08073008c0038587008a129404e931100721df41db818b006e054c16e92dd06d252e201cc18b000e008c252803702a602749888045007204c42d08109008e3f748e583c7238a09ec1494047935e017c09a4039800e008c01b84a503d20274988804500f200cc01c81ad053e0bdc7d7921903420e9201cc023000e0114252809d262200dc0c58153007211940f485871e5649349d481e51d021d146ab834b23e900e60c683290342040201bc0070046129404e931102e5008e0c580231066001c0c580370e62026402c894f0616292401c87631866314a01cc18b00461bac01a818b000e00dc02c894f0616008c022809d0152011c12b85a1004e237409d8360806f01c401180370092041a01bc037004601c40248043008e06840c581530dae0aac1878038806f008c0388049000e010c02381a10152011404e85750316163415a855d006e1cd406f864b0baa0aac01c40df81be2ecc09c86b30dcd037e0978a7b03c9031e14a81db01bd01c60118007013a15d40c580710b1a1bac08740718046062c063807081fb03f4169829f247103f67d382851f3d031e0c58045023a054c117803480e31bac0c74023800e062c07e82bb0046527420887312b0e586408e80708047001c07e82bb008a062c09682e1018e061452487311dc60264a628023034240441404185800e0aec0c581530f36069c1ce8a0c818f04b40c2800701fa130400b82bb097e14c44a78151018e069e1708007057601140c5816b050213d404c8022830b001c096872f05c203f415d8045013a062c05a825703461eac0c7811d13ce061427a8098825b03f429880450a8615042ba82e3013a062c0968a490e62068c7e08762825b03f42608017000e0aec25f8541008a027400e818b025a04740a997f9285625ac0a896510069064605891c120ca02248c8412d808a0fc408340fd8316263c09680fd0352069c00b415ba4720bdc9074139825e106409d91f120fe48442bd923c825f49341429244825b01141f891bb01c24682087c139031d03f6003857503161404385898f008a16240f493a907e2118400b8191034200d2022c007031605f425c898f03d2011400b81a908c20692022c0070ab6062c25c815b008a068a04ec1cd000d00e60588039013a03841ae8fd4813b467c8c28755078500e68ce80e12365001e0c58039000e0cb404e80ad01fa0684096812903220b9408494ef06e2080207ec32d015a028c2ba837705c20b9c172846101fa536c097848303765384a21810e83771e7c1974007800e0cb20b9c7310ec100e60c5801d034605142c881ce801f001c01c800f0826123ca69842c807305cc11580390a2e0d341f341ad83ca0c040d641538c9a019c0a9410182021d4415891e702ee41e2080d1f5020242120c6d231056249320c1d2310542486209ac135053e035490a415381ae) (q (ReplayFast.packedGroup 6 0x4bf43dc81ef20b500e601180b3033e035c059814b004600e4080810b015206841048046807300e401181a1016602a410480ba8243040404f80a9020e119414593a8817706841478007017636540fe8dc2820f04040cf81a102e6119476d4059a4120ac490a40398152008c08581a101660824003819f025e052c01c80590177049c0d0828f000e067c132800d01760ba46c640bb8462042c0d0828f05d236ec1a391f480b319a41478baf1c160c842ab812704ca370c080810b17d63884023c059008d00e6013848d04120a3c043938501ae02ec5d78dc31c160c847108557024e003445d8063007207dcb0640d7824e099205dd38501e20ba41d48d8d1c1a0d1cb7c875123e9008e0d080b301520824003819f024204ec05d8023020d02ee14780f1075202ec8eb906b01ae13341328e0b0406056205dc151017504ee0d080b30152082414780b10242001c0a5813b040603c40708285075206b40ac8d9503fb382c71087db1aad05661748158835b011414780230466038c7f383c705d209420acce0d1e52353a0a8c34d096d04860908045035a0032090c173039a04bc0908bb11b8a0544bf0869b042a2162090c14b016602a40d08209051e1aec03d8027008a04bc0908dbb255253046998eaf1921048611d808707520e2c1e2885910b6217c3fb88fb0fc2048409180b901a2056412f810682b3555c337910502e61564a609557143a4bec335880b061e20dc77c8b7482a32ec46e28bf529e5035e17b91e8812b0a8490e405785620bdc90040238046055c1f780d7001e17f4011864b000e011402b8e83298e09e49674057801e17f4011864b0ef2001c06b814b00ae07f42da804d0822025400b846103fe05440ac93a882a307e44e8815083ff104404a817309ee152c0acc10501b1015e13092cf044a038c02b894c81af003c3e995dc8047008c0d096d68047175c01a400f82b2008c0ab800f03fe035c136964283ff003c022817309fa082c0ff879a84db02cc136400f82b2008c0ab817305020a242fd88f7033e5794007428982e613f49e1820b0da2596a140c1730c4e23dc0cf826dabca114a0acc02302e6066c28185fb11ed008e0ab8023031659dc11585030a6215042a2826d03420564749426d8e5e062c3bc81732dae263419386050032191a0c2cf3d004d055e0c0819b003706040c284b902e639fc5f480dd03d2006c0e24093897205cc0c081a1012607a4136818f038a39fc06dc01b01b9024e7588180808b055c06d809302960114140807b2686370a140c26d009a150456f40458512036c049812f029605cc202804505264d8c73f84ff09fa175414a8693033e03cc1cf9601021e5184ab78d43126a4d3a0abc15705025f82149c405008a0a4a14aca590baa085c026868f0cbe5972149d677033e05aa136c173009a035c7554045897e150414480db012605cc202965d26c60a4c0cf8045016609b40574293880a5a743178ce28513054c25c81811d6251ea0abc12f17220ea406d80930cd205cc0ab876f0f36043c2a68bea82af052c013812f1762024c00680db025e0e2cb52885f0f7a216c3fb885924da0ea43348baf0776251429481af028a06045d3970916ea28b41878b8328c20d1c23d40db825e05cc0e680db1762036c0b981cd04ea2164bf08dc481b7036c33483990ab2555c3a4815711f10a0642c8275a4da53cc0abc69b0429036e0978b910cd20ea462c40b18296009a049c27503420a040cf82030cd205cc14486d70d96043c115854d0fa6111c187800701b6055c149809301610a4e6ac8d331a4e5d6c1c689050f82148c6ab40db8dc21b5c11587d3088e036c18780b117fa024ebb7809301c24612144c281015e0a22147c4b904350a26140810682b7056c142839680435f2c1bf830f00410a0613a819f0092176c80a85ad045909d613a828125e6054c25c947a827f04fc54c428184ea05ccb4e86d70d9610fc5e9810e84f70d5407082d31ef909d60c786d703760362136c5d51c9109a6816829f1e7d046e7ed91b702363de2132c04d01ae291212dc25b055a03848cb425ba3460a848cc425784ae0a14158922084af489c156923684a7181c80d40379b9a307c6e38349000e35d2002c0370009016602c8004849309b4002422f874a0012116d2bf000908ae2108004844f08b4002421f8742001210dd091000901be0378004842b0a5c00241d783ae0012103c2070009083e1d98004841b3e74002420b85760012104c2a90009080e1058004838b07140024201a63a00120d2c1a5000907e615a800483cb24fc00241db86d600120e7c1f90009073616880048397099400241c9a97a00120ddcf4d000906d67a580048367256400241ad94ae00120d3ced50009065e46f8004832b22fc002418d8b2e00120abc1570009061652e80048303264c002417987ee00120b9c571000905862b9800482a7156c002414b839a00120a3c795000904e63cb8004825f072c002412d894e0012093c4a50009044e3c98004821f1634002410b8b160012082c589000904062c3800481f7161400240f78b060012079c55d000903c66e182e91b7501fe03f800481cf095452c40df9eea0b4c8d940c98e36050a061d2ed2c5d02be0028405130902b61ba92dc8147127c002409d88d63cba03fc58b026901ee09d802680e32a5c002405f8652) (ReplayFast.packedGroup 6 0x17607b810b0bfa175436b804d02261a3c10b865f008a3eda02cc10b008e2c6c02f40578556018a01ec6d70b7500de36b86cb00532f4c0d9402382060cf2002c78304d500060118019033e052c020822d00ba51840008057006e08440d084e3000a130c18a80c5061e00a48959049225e1d5c0bb4029805241d491482f900cd00a63ab8089049641dc17d8c06800b45ac82890f30eae4bd497f835e800300640d0822f09c606840cf80190296008c020822d042200dc02b800100b200f4b3b84bf000a140c2258605008a02dc034916f214a00a42c785990bde45ec483874322fa0d7c17e84cf03cd00a609b806b00524e3443a887925d60d7c1b18347069225ec0a687a880d31d5c2f4835f1122225c98088c5068201ac85190a70d8616fc1b74059a06a41540358407056100f60008057006e067c0a5802300320104b3b8531045a084400281a109c6001c5248c4308961814022822b016e5184a078785007a1e6c82a904120ae092c048403d98860c54a07803d0bd2022401490888003015c0cf814b0046006402096770a8a140c38a822d0422001402481a1025e138c4958075098602d4a118017062a031402280b7061e01a43ab85e906be22449808341000201ac0368089220a425c84a86c30b820162036d033088640fa034c4e3007a420c825875505f6248c5be403d807a424c89a806b026e1d5412c403d85f200f487380678eaa133c6af403d80d604dc01e402980d600a202bc19f0296008c00c8041000a015c30280b7006e59dc2a2822d0422140c1ed81a109c6019c095915920da430449584c3026e01ac88b8315007b4ebc0e9803d05a9019e0cf814b0046006402080372cee1514281822d0342019c8aa90691256130c88a80c5061e478c3a884cf05fe357a033c19f0296008c00c804100ae112c0228037045a068427185e900ce130c18a8ea70b7a01a48f690c520de4e34035911c80d317a4195806b217e430c81c86c300b1019e271909f00d60cac8ae4057806e00640cf814b004601041168211000e130c8aa82b122b100de0cf814b00460064020822d0422015c0338037055a0ac40da91f4806f019c02b85f700da067c0a580230032010411681a109c6112c1a0804510f24bac1b1806909c617dc036834110f24bac1af887b118a112c109821106563a9ca3091f72686031c2de803680d3084483684cf23e5019e02b85f700da067c0a580230032010411682110342138c02e834110f20c4c975835f0eaa1d5c0338317275e420a033c041045a0844873405d8032068411740578032068411780570032067c0a58023008208b410881a109c6112c022805d21aa435c3ab85eb048a16fc061835e80bb08b410884e300d20c5c02e9075026e09643aa922880bb1d5c822805d06bd015e0cf814b00460064020822d07b606842719069217a04ac2f58057089601148ee91e10b7e1b0c8f18059899e1d440db836280af516488a91e304820c22020c04900ee110405a40378d860db2015c1011e8900a609b936f0681006601491850052052c00c8077004600ac05a8043005a001c96297cb0342067c09784e3008200dc878908f1f8607540348137062e05d43f687f10f52206c05c90092ca211f415991250be2088201bc14b025e06840cf8023051e00ac00380192f964b14014804109c6015c01b82e9099e30fc11e916480af0a3cbe592c50082029417c97cb00ae0c3c5ff405780ee02d401680570e860be40e98087099e132402c8ab3029e2d1c1ab81c3029221144248c2725fa21bc7b181ee80b34b1402c8113280d0166c008c4080af1d0c17c8c1117ee302ca3884c903866072020d03b208e015c82740298296006403b8023005602d40218007258a5f2c0d082f700520164020810b210a00ac00c814b0342008cbe58007258a01dc05a804300520164020828f0046001c085814b00cd00de01b809506a20d146ce409598220d1c6244067899a4b14be58a7b186d010617b80e1051e0114882804120f50166014802b01c2052c00c8077004602d40218007258a5f2c0d0828f033e17f40258045220a010481e905300af0c5c11e8c0e8083038426682f900823f342bc9170808308f461b4029805603840a5801900ee008c05a8043000e4b14be581a1033e00a42fe804b008a44148ab8fdf20d642fc8f581d30ba201a401384cd051a010427c80cd0815012e085812700961932014c02b05ee03840d084e3036a00a2015c4050033015c00c80ae805347d4838802b23b500660cf800500ae1814b3b85450a8214c42818023029605cc2fd844f008a043c3ad80191c9201643cd8197049226dc014405980ae113c0cf85032cee14c40b9810f0eb6150425f89072cb9015e0cf96770a62140c011800705ba2b940d985030bf605cc3ad88f6808f011c1428056808f011c15680e12405011e04a920a8073016415082f72459008e05980a9008e0684104806705ba027c0548023013a005c13f810b0072011c3b280ad024102760cf81070009019e05980071d3a008c0858039008e1d9405980a90342082413182dd01820482023c19f02e600e406987430046040408580b3015206841048007013e08ec097806704be097431682cb003e117c0dc81710a96005c141834f08da11ac090809d1caa199c1de8131054a0a1c17682ef063e00bc8ca8353108a)))) (q (q (ReplayFast.packedGroup 6 0x10e097803701621aec1c5856b075203244b18bcf00861564c108c47050e2facaaf88590e461c7c2e3926d0fb21e32021cbcf1f062d7201ec38b078a216493692710ada57fcaa1816709de00f43558e20807b0e2c1e2885b11f61fdc3e088590ab2557ca688e952aae076429685c701a221bc32a88cf0cf100de0278029829607aa00ac127009e005409c803700ca00a4023833b0ec900a601b8015027204bc0a5804f0c7e50440eb824f005100de00a804f007a00dc0118195260500de09c8037006900f600a8139009e05ac0c780378366054c4b34015809e005401e803711ea436404c941504cd00de01e803702d6012402c8015009e052c02183f3024a022c1e34037807a43640218037072a015a02cc03d002a010c02e806704be4efc02c406782de0ab41428fec80bb01747f582c11e71017616982ad1e6d016601e801504c21224131403d802a013c021803d008e008c12f805900ba0ab40708fe280b3010c023804f029607ac16483c7006e0aaa01ec14b03d600f40c782a70b56167c301805900ce0b241e3406782320a140708fe680b30164114403da82223b4012c14b030900560278069002a009447a803d00de50442fe827b0c96019c16980e10bb208f47a8406f829623d40f5818f06760b246e1838b02861c940cf83391b2900f60a5804f03d60b2461f4025802a008c0cf8069009e052c0f5802501c200f2012c015008e013c037401580d2013c0a581eb01120054048816b00920fcc05a807305d60092048d0d909124e642ff8008802b052c027809127b24e6400a80110dd617ec2ff85f9025e066424d97db03ad024661f816b00920fcc045c2eb2035009614280248113052c020939b009e23d486c968d0122406c61f4069809e01a404488f527364364543808b01234f7417586eb07e50226034804f029607ac097804f011205ac024819f07e60bac07240898296013c9ec93990026004437585fb0bfe17e41c0849b1ad101a6097804f029607ac0218069008e008c0cf80e500df17ec175864a80d3052c47a8069282223cc47685fd0102192c2ec82eb0c360ce479e808880d323d40a5818f2f960cec543808a808701a4021814b009e525405f806e80d301a4011944902d501a6027814b292a1054479859f276a063c05f804300dd013e027809502ae0fbc98180690122001c327901a80d301a4027809502ae13c49818127003a02440a380fd301e0552034c069009e001c04a83ef0122193c9799303024e007436f81f90d36058c9ab8bae812b049c02780010069024609c8767009e049c0008195260600d2027c4a10002013cb004089957a2a64558870f1565013e0448633094218f40ab8641000204bc0a58203087e4054a30800f0022013c02986eb031627cc004820f023604fa044c00119a9021635f878c80eb12ec1064065829601242788b1b27b243641f9981102a6167c0ab82a703d606840cf84db165a1d9c25e813900f644140028d5500ca4d24086820080cb09bc12b86bd243a13ac86f4005800a28e202dc05b00ea042c042405b80ca016c03ac10b1f59016e06a805a80cb016c07080d51f35016e03a805b1e4e3c1c2eb85b480b7022403a8ed7012204b4232846d012a019420781a500b6518c3d5930300560e0c7f99081205e492c8e480fb022a133c3a3875d1665019676b90d908da11ac47a896701320934043806480b73b5c86c846d08ca0694a3187ab26063fcc8409133205e492c872813703a6016c17f8a4c812b024408592168123022404882d32419024604480751dae024404e81a52606025204ec09901290196899902f249245e4925908100ca4a0c10e409188ee022403a8091012b0b4c91a4091829643649ec804f05563cf456282d306c1022603a8ed71f1e3e9472e85d707de0fcc0a9801111e64e9c23280de80eb0a7c7c78fab050a3e6c72e860f1dae01d48e4846927ba3d2486c8f5308ca00ac47a8967049a13541848f4080eb1bb43a882851f3639743078ed721b23d4c03a84c702a622e412681f31e82021e0b0846509a901d686c8f530ea20a147cd87ab1e82133c0f9812706020032036c06d1f2e0ab47d1406d85a60b04912406b834a4c0a034c1530365019e033916301aa3d82033c0e105a63d7202ecfeb05423f9202cc0210dcd00ee2cf803b009901160b0810e807b00f427484eb219d00f64d190ca8043042c022810b004203dc02c805d023a00f401194770cf64bca02ec021021601642ea86d701ee044c9b1868e807b008402c85d5007a1b5c07b810b26c61a3c12a807b03d6067c072402180ba042c010859f0bb6063c03b8019082900860a580670d9a051c09c805d020a042c03580771636056c03480212f9604bc00c81a1082a1374121825303ee0552034c06b1636006447a40218216041402e8067028e1b340358b1b0002042c03b81470272041420a824300d24e0426b81a104a6098c010406980da5de4034406d825e098cb28406b831e4364979934d27fe51ec0e2801300224e0447a8415048601a4097811080d3350c1b292ac80cf017407b810b00ce063c86c92f328ee4d349ff81c5165a004420a936901ce296428e84870ef604bc6a197da80cf042c034807b021601a40338001067501a603b812901ce105412a868f2806246a033cb1b00ba1d8c0859343003206840f584dd0619) (q (ReplayFast.packedGroup 6 0x214444084b1096a59dc280859d08ca11ac34f8e6f2751011e051803d003a2e440038d73075a370c38e92c1122220240de8163007100f60a581eb025e2e442b6814b03d60054051801701e600f46e18113038634cc0238d732f1236ec13e81c92f0a1d8425d851d0e81011e00b81c90296009c00b81c31a660e4408983b5091a03cc00a8205023e03a40778ce9076e088c11a88030fee5c240d58dbb028a137404d9784807b052c1da8027002e03cc00a800d2956591cb24891119d235cc404810b046900ce051969c802f052c0138dc50732156400a800d025e2e44a609647192233a401e8047039607acb248d7300660edc0f08d33009e1fd447c9425035e1dd40a282fd09ba029c00b404f876a15bc938926d143e5564b72878b29e602f432d87af02f5005e0be872b04f20e642ac87f511f206c43bb80cb0cd20abc084823906ce53640ee83ed002d011e0a5803d004e04bc5c88015001a591c6748dc5298232441da83990ab236ec9548d33008e042c0f08d732c9207ac0e780511432013a028c00104ea19f40d1404f87360ed42b783990ab2058c0cf819b26ae5b940c783d50046540c34d88030eee17f489b866912dd011e0a580271b8a04bc6dd92a91a6600f400a800d298232445c880470296009c00a800d2c8e33a41da81cf00e207ac29a964900f235ca023c0111432067c1518043a7ba1d8201ec14b1b8a04bc5c883b51b86013c0f581cf039603c201dd3030ecd00e6085801080330ed40e740118076471401d80470296010c00880390032019c19d83390eca00f417b921a807700440448047024e052c0218011003207ac029803b04ba010c023814b002200640f58053024e060c01d825f04760142029c04306e613a40bf40478296010c00890bb00a6011c03b801500320684105821b03d60cec9b48765058e0b2427683cf1c5d014e021801100a60064a0840538296010c0088015003207ac03d89888087004402181a10416087a021c011091a010a028d0bb058e0b24275805122da04f48984011802200ae03680d90056014c91e82d31f51014e14f82851f4500ae04c818d2605004600890bb00a604cc02d813503d200ac02a90d911ea021c1238069053e3d5c7d783091e8501a692691390612421202dce65053e3caa02ac02b12cd014e0088135029642ec02a84ed03d605cc9b9946125e6518c02d805509da04d43a287ab00a501567d8829f249d014e029829f1f5e3d5c7a188ab03e9014e92691391fea421414681f4802300441fc82a3029642ec27581eb045a1bacbfc4011824e052c85d806900220a8c029805520f244c403781eb02fe01ac07c406fa176140c572806b84760c24918401180d20044232884708da052c18c806b0dd640ac013814b00260454be78fe880d707a4732806b1f2101a69ec83a280b317f41c140499f4213a47c94041810607aa01fc2cf076e061a01bc16103c9008e2298022803f30742bf8b488007007c0598002803f00fc24680370296005400081eb06fa019415682c9050a469419d88f5033e0c7c19c8068800704bc01f814b002a007c00180ab00f5007e00a800d02960104024803f091a00dc02c801f07623b4c03282db075501660a98105256a0ae200fc037007e067c0a5800103d6020c0d082cd01ee01bc36186c100b213ac85b90b50c02176c32e801f00ea3a9a02cc1a1002a469c8d485db0cba18040a08541056d000e01f848d006e022c0018058811700dc0a580b500ee0b72039c0150019016601b80592036067202cc71500b100fe01b81a1008601cc051803e80df469427590b2808700fc0a5844b0882067c00080ff03d500fe01b81a1000200bc8d88073056201241f991a30b3e0a9a017c043007e068402485b7043e151411383f109760fcc86c8001033e0684187859f005e052c0f5803717f6042c2b1873d062a06440e382ff1aad010e01f81a1009216dc10f8545044e052c0008094807f052c00081eb006e0b7419d819f021626aa01bc14b012200fc01b8043011500de01f84e32822068400a819f17f6020c07f85fb0076086411d802f006e42bc1508489215900fe2719411089e00fc0cf80fe807f067c226806f0166138ca088083007e18dc175403f813a00fc26680830bf60054323874304ed02768cb84eb2159010e0a5848d002a113410885d700ca055c9558043012b07ac0cf8082812300040f5408b891a096c044c001282101be0d0905b0296038422381a1000207ac0cf8bfa8007005411d818f08a20ec405080ab034201cc037905920c21d5c122824b000641343058a670bba0bc4006406f831e06840398089230a462c03788650c2621ac44683028113063c05081a100e6114405583b10112466c01f84cd04ee071c8e040898476068400a857b048a092c8a191010c16299c2ee84dd233e467426786c31c1101ce8cc91b1231215ec82f406fa30a462c29c905880d32c0c16d8daa80cf028c47a406189aa1eaa02ccc1d00af2f545a4403d83d600540308231007901360b083f101b60fca01dc44f0bf600ec32440438bfa013201ec7251b2900de27581370ad246aa00ac015034e04bc01e8b91008600f400a8037009e081c6e2404f8ab20e642b6871b076a0b0ca3f86ab1cce242c48887f70bce20240ae81bc8087370c01ec015040e0e2c01b80b10086050c1d386bb0079) (ReplayFast.packedGroup 5 0xa41c587630e2a050a015d1d7219a482c83991630fe6483a008c00d00e600540158031002201141058037003a00bc90880031f46012c922402f8a9a0ea41c58be9078a00a442d87f700ae57fc01797c080af0ea41c583c510b62ec45d3856b02861c7c3918beb0cd612cc02d8c048063004402287670c6e1bac0bc402b802a01141058037001a01cc0cf802b0062518403681930ece190c21f8059283a5a3c38a805680db058c0148045003a01b48dd4031802a00340cf802b0336058c022801d00e606ec014806d1f4641fc908803101e901b62a683a907160f1442c927124da01445f5806b8ad60212030c16100c101060a5804080d3058414e406785b602c202dc1c1016101660b0831080ab052ca4a405382965f6a021c1612eb100ee0a592de805f045c058402d822a02c200ac10b014600440cf819b00a6005401d807f0546020442340158216028c00881e90202015400a807f00b20a8a00ac10b0146004486c8043005e4f640168381062a00443b0801503e20cc411d805b05823da47a18f571f5e0bfc40a405ba26251c491840558a8a0832029c10b014600440cf819b0202014c0c0803a80a7028c00881e905464ac473280d51e1d006e05896471a15006693896e502c6006400d4051adca2ec2017c02f00bd013e0b0837b098900160f1800480970fd406a4047814609c201fc0a3132d00f60518926807310fc04c40278146597200ac01502d9006e01c8274802f052c0b1871509da5c4c0f5400d8296009c00a800d002e1da400d812f172200f46e1964719d200fc6dd80471ae6012c699839d0e19012e0a5850d2e123bf40f54047829600fc00d812f172200f46e196490e3a07ac49180f0807f052c013801b025e2e4400a803d1b86024c0f5968101d200fc07180031e7900fe0a58017004e006c00a800d007a370c0978b91012607acb248d732c8e33a41db968101d20e7c4ef8279183a184c16481970cd20f340ef88830d36178a01ec017003600760b081cc8037052c00e8d73003607ac0978b91076a15b400a8027007a3074246801701e6028c0478a711dce33a407480470226013c1f089ed009617e401f404f82261d9a023c14b003607ac1648dc2803b052c00d81eb025e59245c8401b814600f400b80150036044c000816c803700745c8856f000e35cc1d68dc30e3a4b044888809037a03c40b1801a807b00f400e8b910ade052c00a80a3007a00745c880071ae60eb40b0848d004e005c0798769001a283c02381c303b634cc6dd829107220b64b8487f50ff649c442687e1105606fc0de80ed01d6058c0b281c91922038c10281ed04e6048c04687ad0f6e))) (q (ReplayFast.packedGroup 4 0x4b02002cbaf00070044010875b002a007400680730056000c0048163033600141c583a92d4a216442d927124da23ec0288013087e007c0148069008612e49e1803d004e393c74b86b500a5007e035955680270e2cb52885924e201441d484dd037600a4aa18ba70aaa015a002c015004200ac0018005087e46648db804b1ee1001600680150022008401580090336000c31586430046004c062818900d212e411b94610c364414187800517f9004e0148015002200843ad80030092468c2a891b880131d6c00181a3028a190c082801d07165a9400f885b0fee00b433f8409087e068c31b8643003a00bc9628031002606a408483bd00120094ac89723060a0a6c183803a8063051406e84630f0e08fcb3f8e0c805f102421f86b10346190c19c848b28861c4c19b85370212393c1bc80dd08be013a016c6b1008100ae00880210eb600540398067005600040cf941101ca00a2015c00d00e60054008802b0041007e00f8c4080571d6c01a8067003a43642eb930311aa44149da81813022001401480391ab2012402e838d005a57fc5ba402180220054039802f03d2019c010802b00be033c0c7876327ba068c375804d00c201f402a847503a209a40168d288057019c000819f0342019401482dd11ea0cec01582f7012d00be00680030066) (q (ReplayFast.packedGroup 3 0x2e14001800510b249b40b480290f1614a442e87bb10b61fdc41e800b00e61a6c1c581af000e028c01f804702c62e0c000889b16e9001e0018005028a001c1188b83068e1d640c08ba680172e141d4885924da1e22004c0030016055c004400b8006001409782e9174d00261648028800b00341c597e110b2000c0648010800300140008405001e00ca002c743000704bc00180091b2a003400297e110b249c4aa280108013000c5d7800d062a000c03980091c420e34bef88590016004600c8028801300240018073001a006c58c815f00c50026001800d000a355c1c397df10b2216c938926d0fee5c2470596e5002e) (ReplayFast.packedGroup 1 0x12f0006000400380290e3a002438a800503f62e0a003c0030e3600060028b910752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39714 : (runProg 6 (evenMask 217) (s39714,get4 s39714 0) p39714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h63 h64 h76 h80 h88 h92 h96 h102 h103 h108 h122 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R Z7067 u64 64),(R u1 Z3 1)⟩,⟨Z926,Z4502,Z7733,Z926⟩,⟨Z1789,Z5346,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z5783,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3663,Z7278,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4668,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2024 103),(R (R Z5445 u38 38) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2762,(R (R Z6186 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z333 103),Z3877,(R (R Z7502 u24 24) u88 88),(R u103 Z333 103)⟩,⟨Z1328,Z4845,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z5549,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2958,Z6540,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z543 76),(R Z4272 u96 96),(R Z7626 u64 64),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),Z5248,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2470 80),(R (R Z5663 u38 38) u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3207 u122 122),(R Z6831 u92 92),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7113 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z962,(R Z4534 u96 96),Z7772,Z962⟩,⟨(R u44 Z1823 44),(R Z5367 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2653,(R (R Z5814 u38 38) u102 102),Z2653,Z2653⟩⟩,⟨⟨(R u76 Z176 76),Z3741,Z7323,(R u76 Z176 76)⟩,⟨Z1139,Z4774,Z1139,Z1139⟩,⟨(R u103 Z2062 103),Z5466,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2794,Z6288,Z2794,Z2794⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3990,Z7522,(R (R Z378 u16 16) u24 24)⟩,⟨Z1381,(R (R Z4869 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5582,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3012 63),(R Z6600 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4334 u38 38) u102 102),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3315 u96 96) u127 127),Z6861,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7202,(R u1 Z45 1)⟩,⟨Z993,Z4573,(R Z7811 u64 64),Z993⟩,⟨Z1848,(R (R Z5388 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2673,Z5869,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R Z7347 u92 92),(R u65 Z226 65)⟩,⟨Z1187,Z4800,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z5496,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R (R (R Z7567 u24 24) u88 88) u92 92),(R u65 Z447 65)⟩,⟨Z1415,Z5194,Z1415,Z1415⟩,⟨(R u109 Z2322 109),(R (R Z5608 u38 38) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3051 u127 127),Z6759,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z750 u13 13),Z4397,(R (R (R Z7675 u24 24) u88 88) u122 122),(R Z750 u13 13)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5300,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z6948 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R (R Z7232 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4604 u38 38) u102 102),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5422 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6020 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3830,Z7375,(R Z296 u102 102)⟩,⟨(R u93 Z1281 93),Z4824,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5528,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z2888 u88 88),(R (R (R Z6484 u24 24) u88 88) u122 122),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z510 u78 78),Z4238,Z7588,(R Z510 u78 78)⟩,⟨(R u29 Z1477 29),Z5223,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5636,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u122 122),Z6810,(R (R (R Z3101 u92 92) u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4454,(R Z7700 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1735 u38 38),Z5323,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2574 u122 122),(R Z5750 u96 96),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3395,(R (R Z6991 u64 64) u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7085,(R u1 Z11 1)⟩,⟨Z930,(R Z4513 u96 96),(R Z7740 u64 64),Z930⟩,⟨(R u103 Z1798 103),Z5350,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z147,Z3689,Z7307,Z147⟩,⟨Z1101,Z4684,Z1101,Z1101⟩,⟨(R u103 Z2028 103),Z5450,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2773,Z6196,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),Z3881,(R (R Z7507 u24 24) u88 88),(R u103 Z342 103)⟩,⟨(R Z1354 u92 92),(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2243 44),(R (R Z5555 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4280 u38 38) u102 102),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5253,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2477 80),Z5669,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R (R Z7127 u64 64) u92 92),(R u65 Z32 65)⟩,⟨Z970,(R Z4542 u96 96),(R Z7784 u122 122),Z970⟩,⟨(R u44 Z1829 44),(R (R Z5373 u38 38) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2661,Z5843,Z2661,Z2661⟩⟩,⟨⟨(R u76 Z181 76),Z3762,(R Z7331 u64 64),(R u76 Z181 76)⟩,⟨(R Z1143 u88 88),Z4781,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2066 103),Z5471,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2810 u39 39),(R Z6392 u122 122),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z384 80),Z4010,(R Z7530 u64 64),(R u80 Z384 80)⟩,⟨Z1400,(R (R Z4873 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z5592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,(R Z6664 u122 122),Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4358,(R (R Z7656 u24 24) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5279 u38 38) u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z5700,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z6873 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3586,Z7206,(R u65 Z65 65)⟩,⟨Z1003,Z4582,Z7833,Z1003⟩,⟨Z1856,Z5400,Z1856,Z1856⟩,⟨Z2677,(R (R Z5982 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3810,(R (R Z7352 u64 64) u92 92),Z244⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨(R u44 Z2149 44),Z5501,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6456 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4206,(R (R Z7572 u24 24) u88 88),(R u14 Z466 14)⟩,⟨Z1422,(R (R Z5199 u38 38) u102 102),Z1422,Z1422⟩,⟨(R u109 Z2326 109),Z5613,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3056,Z6774,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4409,(R (R Z7680 u24 24) u88 88),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5305,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z5733 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R Z6958 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R Z7239 u92 92),(R u1 Z102 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4610 u38 38) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2008 103),Z5427,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2734,(R (R Z6054 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3847,Z7386,Z300⟩,⟨(R u93 Z1293 93),(R (R Z4829 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2892 u88 88),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z529,Z4246,Z7597,Z529⟩,⟨(R u93 Z1486 93),Z5228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z5643,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z897,(R Z4470 u96 96),(R Z7706 u92 92),Z897⟩,⟨Z1753,Z5328,Z1753,Z1753⟩,⟨(R u49 Z2578 49),(R (R Z5757 u38 38) u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3418,(R Z7000 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z7094 u64 64),(R u65 Z19 65)⟩,⟨Z934,(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z7747 u64 64),Z934⟩,⟨(R u103 Z1809 103),Z5356,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2645,(R (R Z5803 u38 38) u102 102),Z2645,Z2645⟩⟩,⟨⟨(R Z162 u12 12),Z3725,Z7311,(R Z162 u12 12)⟩,⟨(R Z1117 u24 24),Z4702,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2048,(R (R (R Z5455 u38 38) u96 96) u102 102),Z2048,Z2048⟩,⟨Z2782,(R (R Z6246 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z347,Z3885,(R (R (R Z7511 u24 24) u64 64) u88 88),Z347⟩,⟨(R Z1358 u122 122),(R Z4857 u96 96),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u44 Z2248 44),Z5567,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2970,(R Z6568 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z554,Z4294,(R (R (R (R Z7640 u24 24) u88 88) u92 92) u122 122),Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2491 49),(R (R Z5675 u38 38) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3301,(R Z6847 u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7172 u64 64),(R u1 Z37 1)⟩,⟨Z983,(R (R Z4554 u38 38) u102 102),(R (R Z7795 u64 64) u122 122),Z983⟩,⟨(R u44 Z1833 44),Z5378,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2665,Z5848,Z2665,Z2665⟩⟩,⟨⟨Z186,Z3767,(R (R Z7335 u24 24) u88 88),Z186⟩,⟨(R Z1147 u88 88),Z4787,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R (R Z5477 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2820,(R Z6408 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4016 u38 38) u102 102),(R Z7538 u64 64),(R u80 Z394 80)⟩,⟨Z1406,Z4885,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z5598 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R (R Z6708 u64 64) u122 122),Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4370,(R (R Z7661 u24 24) u88 88),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5283 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z5711 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,(R Z6883 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7218,(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),(R (R Z4595 u38 38) u102 102),(R (R Z7847 u64 64) u122 122),(R Z1010 u24 24)⟩,⟨(R Z1865 u108 108),Z5405,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,Z5992,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z258 14),Z3817,(R Z7361 u64 64),(R u14 Z258 14)⟩,⟨(R Z1198 u88 88),Z4814,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨Z2871,(R (R Z6464 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u12 12),Z4216,(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z483 u12 12)⟩,⟨Z1431,Z5205,Z1431,Z1431⟩,⟨(R u45 Z2332 45),(R (R Z5619 u38 38) u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3066 44),Z6796,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z830,(R Z4426 u96 96),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u122 122),Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5738 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R (R Z6972 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7247 u64 64) u92 92),(R u65 Z115 65)⟩,⟨(R u29 Z1050 29),Z4650,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2012 103),(R (R Z5434 u38 38) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2747,(R Z6092 u122 122),Z2747,Z2747⟩⟩,⟨⟨Z314,Z3860,Z7491,Z314⟩,⟨Z1309,Z4835,Z1309,Z1309⟩,⟨Z2209,(R Z5539 u96 96),Z2209,Z2209⟩,⟨(R u49 Z2908 49),(R Z6500 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z534 u12 12),Z4258,Z7607,(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),Z5232,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z5653 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3175,(R (R Z6821 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z906,Z4486,(R (R Z7711 u64 64) u92 92),Z906⟩,⟨(R Z1760 u102 102),Z5333,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2588 49),Z5769,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3428,(R Z7013 u122 122),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R (R Z7108 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z955,(R Z4526 u96 96),(R (R Z7767 u64 64) u122 122),Z955⟩,⟨Z1819,Z5361,Z1819,Z1819⟩,⟨Z2649,(R (R Z5808 u38 38) u102 102),Z2649,Z2649⟩⟩,⟨⟨(R Z166 u12 12),Z3732,Z7318,(R Z166 u12 12)⟩,⟨Z1127,Z4768,Z1127,Z1127⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z5460 u96 96),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z2786 u102 102),Z6256,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z360,Z3982,(R Z7517 u92 92),Z360⟩,⟨Z1369,Z4863,Z1369,Z1369⟩,⟨(R u44 Z2256 44),Z5572,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u63 Z3004 63),Z6580,(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z564,Z4322,(R (R Z7644 u24 24) u88 88),Z564⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5264 u96 96),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2496 49),Z5688,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3311 u127 127),Z6857,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R Z7177 u92 92),(R u1 Z41 1)⟩,⟨Z988,Z4565,(R Z7805 u122 122),Z988⟩,⟨Z1837,(R (R Z5384 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2669,Z5857,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R (R Z7341 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z1169 u24 24),Z4792,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2110 109),Z5490,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u127 127),Z6416,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R Z7556 u64 64),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),Z4895,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5603 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u127 127),Z6723,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z742,Z4382,(R (R Z7665 u24 24) u88 88),Z742⟩,⟨(R u93 Z1591 93),Z5295,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z5715 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R (R (R Z7227 u24 24) u88 88) u92 92),Z88⟩,⟨Z1018,(R (R Z4599 u38 38) u102 102),Z1018,Z1018⟩,⟨(R Z1869 u108 108),Z5410,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2693 49),Z6006,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z276,Z3825,Z7366,Z276⟩,⟨(R u29 Z1255 29),Z4819,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R (R Z5523 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,(R (R Z6476 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z499 76),Z4226,(R Z7582 u92 92),(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),Z5215,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5623 u38 38) u102 102),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3074 u64 64),(R (R Z6806 u24 24) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4442,(R Z7691 u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5318 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5743 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R (R Z6978 u24 24) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R Z7264 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4662,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2020 103),Z5440,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2757 u38 38),(R Z6126 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z326 u39 39),Z3873,(R Z7498 u122 122),(R Z326 u39 39)⟩,⟨Z1321,(R (R Z4840 u38 38) u102 102),Z1321,Z1321⟩,⟨Z2232,Z5545,Z2232,Z2232⟩,⟨(R u113 Z2939 113),(R Z6528 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z538,Z4266,Z7618,Z538⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5658 u96 96),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3198,(R (R (R Z6826 u24 24) u88 88) u122 122),Z3198,Z3198⟩⟩,⟨⟨Z921,Z4494,(R (R Z7726 u64 64) u92 92),Z921⟩,⟨Z1765,(R Z5341 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5775,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z7041 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7082,(R u1 Z5 1)⟩,⟨Z927,Z4504,Z7735,Z927⟩,⟨(R Z1791 u39 39),Z5347,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z5786,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3665,(R Z7280 u122 122),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),Z4676,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2025 103),Z5447,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2764,(R (R Z6188 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z335 103),Z3878,(R (R Z7503 u24 24) u88 88),(R u103 Z335 103)⟩,⟨Z1330,Z4846,Z1330,Z1330⟩,⟨(R Z2239 u108 108),(R (R Z5552 u38 38) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2959,Z6546,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z544 76),Z4274,(R (R Z7631 u64 64) u122 122),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),Z5666,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3208,(R Z6834 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,(R (R Z7114 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z967,(R Z4535 u96 96),Z7774,Z967⟩,⟨(R u44 Z1826 44),(R Z5368 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2654,Z5839,Z2654,Z2654⟩⟩,⟨⟨(R u76 Z178 76),Z3756,Z7324,(R u76 Z178 76)⟩,⟨Z1140,(R (R Z4775 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u103 Z2063 103),Z5467,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u63 Z2796 63),(R (R Z6354 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3998,Z7525,(R (R Z379 u16 16) u24 24)⟩,⟨Z1382,(R (R Z4870 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5587 u96 96),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u63 Z3016 63),Z6606,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4336 u38 38) u102 102),(R (R Z7652 u24 24) u88 88),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),Z5273,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5695,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3316 u96 96),(R Z6862 u64 64),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R (R Z7203 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z997,Z4578,(R Z7814 u64 64),Z997⟩,⟨Z1850,Z5397,Z1850,Z1850⟩,⟨Z2674,Z5968,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R Z7348 u92 92),(R u65 Z227 65)⟩,⟨Z1190,(R Z4802 u96 96),Z1190,Z1190⟩,⟨(R u109 Z2128 109),Z5497,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z455,Z4197,(R (R Z7568 u24 24) u88 88),Z455⟩,⟨Z1417,Z5195,Z1417,Z1417⟩,⟨(R u109 Z2323 109),Z5610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,(R Z6763 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z755 80),Z4402,(R (R Z7676 u24 24) u88 88),(R u80 Z755 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5301,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z6949,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7233 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4605 u38 38) u102 102),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5424,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6024,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3842,(R Z7376 u64 64),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),Z4826,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5529,Z2189,Z2189⟩,⟨(R Z2889 u88 88),(R (R Z6486 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z512,Z4241,Z7589,Z512⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5224 u96 96),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2382,Z5638,Z2382,Z2382⟩,⟨(R (R (R Z3102 u92 92) u108 108) u122 122),Z6812,(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z883,Z4458,(R (R Z7702 u92 92) u122 122),Z883⟩,⟨Z1736,Z5324,Z1736,Z1736⟩,⟨Z2575,(R (R Z5754 u38 38) u102 102),Z2575,Z2575⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7086,(R u1 Z12 1)⟩,⟨Z931,(R Z4514 u96 96),Z7742,Z931⟩,⟨Z1799,(R Z5352 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z148,Z3690,(R (R Z7308 u24 24) u88 88),Z148⟩,⟨Z1105,Z4686,Z1105,Z1105⟩,⟨(R u103 Z2029 103),Z5451,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2775,Z6212,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z344 103),Z3882,(R (R Z7508 u24 24) u88 88),(R u103 Z344 103)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z4852 u96 96),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u44 Z2244 44),(R (R Z5556 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2967,(R Z6560 u122 122),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z548 76),Z4286,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5254,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2481 80),Z5670,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6840,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R Z7136 u64 64),(R u65 Z34 65)⟩,⟨Z971,(R Z4546 u96 96),Z7785,Z971⟩,⟨Z1830,Z5375,Z1830,Z1830⟩,⟨Z2662,Z5844,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z182 76),Z3763,(R (R (R Z7332 u24 24) u88 88) u92 92),(R u76 Z182 76)⟩,⟨(R Z1144 u88 88),Z4782,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2073,(R (R Z5474 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u103 Z2816 103),(R (R Z6402 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z386,Z4011,Z7533,Z386⟩,⟨Z1401,(R (R Z4874 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z5593,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,(R Z6670 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4360,(R (R (R Z7657 u24 24) u88 88) u122 122),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R Z6875 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3587,Z7209,(R u65 Z66 65)⟩,⟨Z1004,Z4584,(R Z7834 u122 122),Z1004⟩,⟨Z1857,Z5401,Z1857,Z1857⟩,⟨Z2678,(R (R Z5984 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3813,Z7353,Z247⟩,⟨(R Z1195 u88 88),Z4809,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2150 44),Z5503,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2867,(R (R Z6458 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z476 14),Z4208,(R (R Z7573 u24 24) u88 88),(R u14 Z476 14)⟩,⟨Z1424,Z5202,Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z5614,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3060 44),(R Z6778 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4410,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5307,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5734 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,(R (R Z6959 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R Z7240 u92 92),(R u1 Z103 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4614 u38 38) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2009 103),Z5429,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2736,(R (R Z6056 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z302,Z3848,(R (R Z7396 u64 64) u122 122),Z302⟩,⟨(R u93 Z1299 93),Z4831,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2198 44),(R Z5535 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2893,(R Z6494 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z530,Z4248,Z7599,Z530⟩,⟨(R u93 Z1487 93),Z5229,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5644,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z898,Z4474,(R Z7707 u92 92),Z898⟩,⟨Z1754,(R Z5329 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3422,Z7001,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R Z7095 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z7756 u122 122),Z936⟩,⟨(R u103 Z1810 103),Z5358,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2646,(R (R Z5804 u38 38) u102 102),Z2646,Z2646⟩⟩,⟨⟨(R Z163 u12 12),Z3726,Z7314,(R Z163 u12 12)⟩,⟨(R Z1118 u24 24),Z4704,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2049,(R Z5457 u96 96),Z2049,Z2049⟩,⟨(R Z2783 u102 102),(R (R Z6248 u24 24) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z353,Z3886,(R Z7512 u92 92),Z353⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z4859 u38 38) u102 102),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u44 Z2250 44),Z5568,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2972,Z6570,Z2972,Z2972⟩⟩,⟨⟨Z555,Z4304,(R (R (R Z7641 u24 24) u88 88) u92 92),Z555⟩,⟨(R u29 Z1507 29),(R Z5261 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R (R Z5676 u38 38) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3302,Z6848,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7174,(R u1 Z38 1)⟩,⟨Z984,(R (R Z4556 u38 38) u102 102),(R Z7796 u64 64),Z984⟩,⟨Z1834,Z5379,Z1834,Z1834⟩,⟨Z2666,Z5850,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z187 76),Z3769,(R (R Z7337 u24 24) u88 88),(R u76 Z187 76)⟩,⟨Z1148,(R Z4788 u96 96),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z5478 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z6410,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z397 80),Z4022,Z7552,(R u80 Z397 80)⟩,⟨(R Z1407 u92 92),Z4886,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,(R Z6712 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4378 u96 96),(R (R Z7662 u24 24) u88 88),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5292,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R Z5712 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R (R Z6889 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7219,(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),(R (R Z4596 u38 38) u102 102),(R Z7851 u64 64),(R Z1011 u24 24)⟩,⟨(R Z1866 u108 108),Z5406,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z5994,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3820,Z7362,(R u14 Z261 14)⟩,⟨(R Z1199 u88 88),(R Z4815 u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,Z5519,Z2171,Z2171⟩,⟨Z2872,(R (R Z6470 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4218 u38 38) u102 102),(R Z7578 u92 92),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5206,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5620 u38 38) u102 102),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3067,Z6801,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5315,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2548,(R Z5739 u96 96),Z2548,Z2548⟩,⟨Z3375,(R (R Z6973 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7249,(R u65 Z116 65)⟩,⟨(R u29 Z1051 29),Z4652,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2013 103),Z5436,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2749,Z6118,Z2749,Z2749⟩⟩,⟨⟨Z317,Z3861,Z7492,Z317⟩,⟨Z1310,Z4836,Z1310,Z1310⟩,⟨Z2215,(R Z5540 u96 96),Z2215,Z2215⟩,⟨(R u49 Z2913 49),(R Z6502 u92 92),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z535 u12 12),Z4261,(R Z7609 u122 122),(R Z535 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5236 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3176,(R (R Z6823 u24 24) u88 88),Z3176,Z3176⟩⟩,⟨⟨Z907,Z4490,(R (R Z7720 u92 92) u122 122),Z907⟩,⟨(R Z1761 u102 102),Z5334,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),Z5770,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3430,Z7022,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7109 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z958,(R Z4529 u96 96),(R Z7768 u64 64),Z958⟩,⟨(R u44 Z1820 44),(R Z5363 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2650,(R (R Z5809 u38 38) u102 102),Z2650,Z2650⟩⟩,⟨⟨(R Z167 u12 12),Z3733,(R Z7319 u64 64),(R Z167 u12 12)⟩,⟨Z1128,Z4770,Z1128,Z1128⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5461 u96 96),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2787,Z6260,Z2787,Z2787⟩⟩,⟨⟨Z366,Z3986,(R (R Z7519 u92 92) u122 122),Z366⟩,⟨Z1370,Z4864,Z1370,Z1370⟩,⟨(R u44 Z2259 44),Z5577,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3005 63),(R Z6592 u122 122),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4325 u96 96),(R (R Z7646 u24 24) u88 88),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5265 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2499 49),Z5689,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3312 u96 96) u127 127),Z6858,(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7178,(R u1 Z42 1)⟩,⟨Z989,Z4566,Z7806,Z989⟩,⟨(R u44 Z1838 44),(R (R Z5385 u38 38) u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2670,Z5863,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z3783,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u1 Z200 1)⟩,⟨(R Z1171 u24 24),Z4795,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2115 109),Z5491,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),Z4041,(R Z7560 u64 64),(R u1 Z420 1)⟩,⟨(R Z1411 u92 92),Z4896,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5604 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u127 127),(R Z6730 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4385 u38 38) u102 102),(R (R (R Z7666 u24 24) u64 64) u88 88),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5296,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R (R Z6920 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R (R Z7228 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z4601 u38 38) u102 102),Z1019,Z1019⟩,⟨(R Z1870 u108 108),Z5415,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2694 49),Z6008,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,Z3826,Z7368,Z285⟩,⟨(R u29 Z1260 29),Z4821,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5525,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z2880,(R (R Z6478 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z500 76),Z4228,(R Z7583 u92 92),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),Z5633,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3083,(R Z6807 u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4446,(R (R Z7696 u64 64) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z5744 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3390,(R (R (R Z6979 u24 24) u88 88) u122 122),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7266,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4664,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2021 103),Z5441,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2758 u38 38),Z6136,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z329,Z3874,Z7499,Z329⟩,⟨Z1322,Z4842,Z1322,Z1322⟩,⟨Z2235,Z5546,Z2235,Z2235⟩,⟨(R Z2942 u122 122),Z6534,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4269 u96 96),Z7619,(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),Z5243,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z5659 u96 96),Z2435,Z2435⟩,⟨Z3199,(R (R (R Z6828 u24 24) u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z922,Z4496,(R (R Z7729 u64 64) u92 92),Z922⟩,⟨(R Z1786 u39 39),Z5342,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z5776,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7054,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R (R Z7083 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z928,Z4506,(R Z7738 u122 122),Z928⟩,⟨(R u103 Z1796 103),Z5348,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z139,Z3668,(R Z7282 u64 64),Z139⟩,⟨Z1091,Z4680,Z1091,Z1091⟩,⟨(R u103 Z2026 103),Z5448,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2769,(R Z6190 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z336 103),Z3879,(R (R Z7504 u24 24) u88 88),(R u103 Z336 103)⟩,⟨Z1341,Z4847,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R Z5553 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2962,Z6548,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z545 76),Z4276,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u76 Z545 76)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨Z2475,Z5667,Z2475,Z2475⟩,⟨(R Z3209 u122 122),(R (R Z6836 u92 92) u122 122),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R (R Z7116 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z968,(R Z4536 u96 96),(R Z7775 u64 64),Z968⟩,⟨(R u44 Z1827 44),(R Z5370 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2659,Z5840,Z2659,Z2659⟩⟩,⟨⟨Z179,Z3758,Z7326,Z179⟩,⟨Z1141,Z4777,Z1141,Z1141⟩,⟨(R u103 Z2064 103),Z5469,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u63 Z2802 63),(R (R Z6356 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z380,Z4002,Z7527,Z380⟩,⟨Z1383,(R (R Z4871 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5588,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u63 Z3018 63),Z6624,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4341,(R (R Z7654 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5275,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,(R Z7204 u92 92),(R u65 Z63 65)⟩,⟨Z998,Z4580,(R (R Z7816 u64 64) u122 122),Z998⟩,⟨Z1851,Z5398,Z1851,Z1851⟩,⟨Z2675,Z5976,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R (R Z7350 u92 92) u122 122),(R u65 Z232 65)⟩,⟨Z1191,(R (R Z4804 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2133,Z5499,Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z6452 u24 24) u88 88) u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z459,Z4202,(R (R Z7569 u24 24) u88 88),Z459⟩,⟨Z1418,Z5196,Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5611,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6766,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z758 80),Z4404,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u80 Z758 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5303,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3347,Z6953,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R (R (R Z7235 u24 24) u88 88) u122 122),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R (R Z4606 u38 38) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2004 103),Z5425,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2720 113),(R Z6026 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3843,Z7383,(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1287 93),(R Z4827 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2192 44),Z5530,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2890 u88 88),(R (R Z6488 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z524,Z4242,(R Z7594 u122 122),Z524⟩,⟨(R u93 Z1484 93),Z5225,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5639,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6813,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z894,Z4460,(R Z7703 u92 92),Z894⟩,⟨(R Z1737 u38 38),Z5325,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2576 49),(R (R Z5755 u38 38) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,Z6993,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7089,(R u1 Z14 1)⟩,⟨Z932,(R Z4516 u96 96),Z7743,Z932⟩,⟨Z1800,Z5353,Z1800,Z1800⟩,⟨Z2626,(R (R Z5800 u38 38) u102 102),Z2626,Z2626⟩⟩,⟨⟨Z154,Z3691,(R Z7309 u92 92),Z154⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨Z2030,Z5452,Z2030,Z2030⟩,⟨Z2778,(R Z6224 u122 122),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),Z3883,(R (R (R Z7509 u24 24) u88 88) u122 122),(R u103 Z345 103)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z4854 u96 96),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u44 Z2245 44),(R (R Z5557 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2968,Z6564,Z2968,Z2968⟩⟩,⟨⟨Z550,Z4288,(R (R (R Z7638 u24 24) u88 88) u92 92),Z550⟩,⟨(R u29 Z1504 29),Z5256,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u108 108),(R (R Z5673 u38 38) u102 102),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6842,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7146,Z35⟩,⟨Z979,(R Z4548 u96 96),(R Z7786 u64 64),Z979⟩,⟨Z1831,Z5376,Z1831,Z1831⟩,⟨Z2663,Z5845,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z184 76),Z3764,(R (R Z7333 u24 24) u88 88),(R u76 Z184 76)⟩,⟨(R Z1145 u88 88),Z4785,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2075,(R (R Z5475 u38 38) u102 102),Z2075,Z2075⟩,⟨Z2817,(R (R Z6404 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4013 u38 38) u102 102),Z7534,(R u80 Z390 80)⟩,⟨Z1403,Z4883,Z1403,Z1403⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5594,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3033,(R Z6680 u122 122),Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4361,(R (R Z7658 u24 24) u88 88),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5281 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,(R Z6877 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R (R Z7215 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z4593 u38 38) u102 102),(R (R Z7841 u64 64) u122 122),Z1005⟩,⟨Z1860,Z5403,Z1860,Z1860⟩,⟨Z2679,(R Z5988 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u14 Z249 14),Z3814,Z7354,(R u14 Z249 14)⟩,⟨(R Z1196 u88 88),Z4811,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2151 44),Z5506,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2868,(R (R Z6460 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z477 14),(R Z4210 u96 96),(R (R (R Z7575 u24 24) u88 88) u122 122),(R u14 Z477 14)⟩,⟨Z1426,Z5203,Z1426,Z1426⟩,⟨Z2329,Z5615,Z2329,Z2329⟩,⟨Z3061,Z6793,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4413,(R (R Z7683 u24 24) u88 88),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5308,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5735 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,Z6963,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R Z7242 u92 92),(R u1 Z104 1)⟩,⟨Z1042,(R (R Z4616 u38 38) u102 102),Z1042,Z1042⟩,⟨(R u103 Z2010 103),(R Z5432 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2743,(R Z6058 u92 92),Z2743,Z2743⟩⟩,⟨⟨Z305,Z3854,(R (R Z7489 u24 24) u88 88),Z305⟩,⟨Z1304,Z4833,Z1304,Z1304⟩,⟨(R u44 Z2199 44),(R Z5536 u96 96),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2895 49),(R Z6496 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4254,(R Z7604 u64 64),Z531⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5645,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z901,Z4476,(R (R Z7709 u92 92) u122 122),Z901⟩,⟨Z1758,Z5330,Z1758,Z1758⟩,⟨(R u49 Z2586 49),(R (R Z5759 u38 38) u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7099,(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z7758 u64 64),Z941⟩,⟨Z1815,Z5359,Z1815,Z1815⟩,⟨Z2647,(R (R Z5805 u38 38) u102 102),Z2647,Z2647⟩⟩,⟨⟨Z164,Z3729,Z7315,Z164⟩,⟨(R Z1119 u24 24),Z4722,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2050,(R Z5458 u96 96),Z2050,Z2050⟩,⟨(R Z2784 u102 102),(R Z6250 u92 92),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z354,Z3915,(R Z7513 u92 92),Z354⟩,⟨Z1360,Z4861,Z1360,Z1360⟩,⟨(R u44 Z2253 44),Z5569,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2999,Z6572,Z2999,Z2999⟩⟩,⟨⟨Z556,Z4308,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z556⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5262 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2494 49),(R (R Z5677 u38 38) u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3304,Z6850,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z7175,(R u1 Z39 1)⟩,⟨Z985,Z4562,Z7803,Z985⟩,⟨(R u44 Z1835 44),Z5380,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2667,Z5854,Z2667,Z2667⟩⟩,⟨⟨Z190,Z3771,(R (R Z7338 u24 24) u88 88),Z190⟩,⟨Z1161,Z4789,Z1161,Z1161⟩,⟨(R u45 Z2089 45),(R (R Z5479 u38 38) u102 102),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2829 103),Z6412,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z402 u88 88),Z4024,(R Z7554 u122 122),(R Z402 u88 88)⟩,⟨(R Z1408 u92 92),Z4887,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5601 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R Z6719 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z724,(R Z4380 u96 96),(R (R Z7663 u24 24) u88 88),Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5293,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z5713 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7221,(R u65 Z71 65)⟩,⟨Z1013,(R (R Z4597 u38 38) u102 102),(R (R Z7852 u64 64) u122 122),Z1013⟩,⟨Z1867,Z5408,Z1867,Z1867⟩,⟨(R u49 Z2687 49),Z5996,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3823,Z7364,(R u14 Z264 14)⟩,⟨Z1200,Z4816,Z1200,Z1200⟩,⟨Z2180,(R Z5521 u96 96),Z2180,Z2180⟩,⟨Z2874,(R (R Z6472 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4219 u38 38) u102 102),(R Z7579 u92 92),(R u76 Z489 76)⟩,⟨(R Z1438 u12 12),Z5208,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2335 45),(R (R Z5621 u38 38) u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3068 44),(R Z6803 u122 122),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4433 u38 38) u102 102),(R Z7688 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5316 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5740 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3382,(R (R Z6974 u24 24) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7259,(R u65 Z117 65)⟩,⟨(R u29 Z1057 29),Z4656,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2015 103),Z5437,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2752,(R (R Z6122 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨(R Z322 u39 39),Z3866,Z7495,(R Z322 u39 39)⟩,⟨Z1315,(R Z4838 u96 96),Z1315,Z1315⟩,⟨Z2229,(R (R Z5542 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u113 Z2933 113),(R Z6512 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4262,Z7610,(R Z536 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z5238 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5656 u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6824 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4492,(R (R Z7722 u64 64) u92 92),Z908⟩,⟨Z1762,Z5337,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z5772,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,(R Z7026 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R (R Z7110 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z959,(R Z4530 u96 96),Z7770,Z959⟩,⟨Z1821,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1821,Z1821⟩,⟨Z2651,(R (R Z5811 u38 38) u102 102),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z172 76),Z3735,(R (R Z7320 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1131,Z4772,Z1131,Z1131⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z5462 u96 96),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u63 Z2789 63),Z6272,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3988,(R Z7520 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,Z4865,Z1376,Z1376⟩,⟨(R u44 Z2263 44),Z5578,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u63 Z3006 63),Z6596,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4326 u96 96),(R (R Z7647 u24 24) u88 88),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z5266 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z5690,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u96 96) u127 127),Z6859,(R (R Z3313 u96 96) u127 127),(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7180,(R u1 Z43 1)⟩,⟨Z991,Z4567,(R Z7807 u64 64),Z991⟩,⟨Z1845,(R (R Z5386 u38 38) u102 102),Z1845,Z1845⟩,⟨Z2671,Z5864,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R Z7344 u92 92),(R u1 Z206 1)⟩,⟨(R Z1172 u24 24),Z4796,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2116 109),Z5492,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z6436,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z421 1),Z4042,(R Z7563 u64 64),(R u1 Z421 1)⟩,⟨Z1412,Z4901,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z5605 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,(R (R Z6736 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4386 u38 38) u102 102),(R (R Z7673 u24 24) u88 88),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5298,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2522,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2522,Z2522⟩,⟨Z3335,Z6946,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R (R Z7229 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1025,(R (R Z4602 u38 38) u102 102),Z1025,Z1025⟩,⟨(R (R Z1894 u38 38) u39 39),Z5418,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3827,(R Z7369 u64 64),(R Z294 u78 78)⟩,⟨(R u29 Z1261 29),Z4822,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5526,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z2883,(R (R Z6480 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z501 76),Z4230,(R (R Z7585 u92 92) u122 122),(R u76 Z501 76)⟩,⟨(R u29 Z1473 29),Z5219,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z5634,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3099 u108 108) u122 122),Z6808,(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R Z7697 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u38 38),Z5321,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2555 113),(R Z5745 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z7269 u122 122),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4665,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),(R Z5443 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2759 u38 38),Z6180,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u103 Z330 103),Z3875,(R Z7500 u64 64),(R u103 Z330 103)⟩,⟨Z1323,Z4843,Z1323,Z1323⟩,⟨(R Z2236 u108 108),Z5547,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2947,Z6536,Z2947,Z2947⟩⟩,⟨⟨(R u76 Z541 76),(R Z4270 u96 96),(R Z7620 u122 122),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5244,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2440 44),(R Z5660 u96 96),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3205 u122 122),(R Z6829 u92 92),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z923,Z4498,(R (R (R Z7731 u64 64) u92 92) u122 122),Z923⟩,⟨(R Z1787 u39 39),(R (R Z5343 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),Z5777,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3464,(R Z7084 u92 92),(R u1 Z10 1)⟩,⟨Z929,Z4508,Z7739,Z929⟩,⟨(R u103 Z1797 103),Z5349,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,Z3670,(R (R Z7291 u64 64) u122 122),Z141⟩,⟨Z1095,Z4682,Z1095,Z1095⟩,⟨(R u103 Z2027 103),Z5449,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2771,(R Z6192 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z341 103),Z3880,(R (R Z7506 u24 24) u88 88),(R u103 Z341 103)⟩,⟨Z1350,(R Z4849 u96 96),Z1350,Z1350⟩,⟨Z2241,(R (R Z5554 u38 38) u102 102),Z2241,Z2241⟩,⟨Z2964,Z6552,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4278 u38 38) u102 102),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5252,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),Z5668,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6838 u64 64) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R (R (R Z7117 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z969,(R Z4538 u96 96),Z7783,Z969⟩,⟨Z1828,(R Z5371 u96 96),Z1828,Z1828⟩,⟨Z2660,Z5841,Z2660,Z2660⟩⟩,⟨⟨Z180,Z3759,Z7327,Z180⟩,⟨(R Z1142 u88 88),Z4780,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2065 103),Z5470,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z2805 63),(R Z6360 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4006 u96 96),(R Z7528 u122 122),(R u80 Z381 80)⟩,⟨Z1386,(R (R Z4872 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5589 u38 38) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3023,Z6656,Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4357,(R (R Z7655 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z5699,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R Z6871 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,Z7205,(R u65 Z64 65)⟩,⟨Z999,Z4581,(R Z7817 u64 64),Z999⟩,⟨Z1854,Z5399,Z1854,Z1854⟩,⟨Z2676,Z5980,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7351 u92 92),(R u65 Z233 65)⟩,⟨Z1192,Z4806,Z1192,Z1192⟩,⟨Z2136,Z5500,Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6454 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4204,(R (R Z7570 u24 24) u88 88),(R u14 Z465 14)⟩,⟨Z1420,(R Z5197 u96 96),Z1420,Z1420⟩,⟨(R u109 Z2325 109),Z5612,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3055 44),Z6770,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z776,Z4406,(R (R Z7678 u24 24) u88 88),Z776⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5304,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z5732 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,Z6957,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R Z1039 u92 92),(R (R Z4608 u38 38) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2007 103),Z5426,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2731,Z6046,Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3845,(R Z7385 u122 122),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),Z4828,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2196 44),(R Z5532 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2891 u88 88),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z525,Z4244,(R Z7596 u64 64),Z525⟩,⟨(R u93 Z1485 93),(R (R Z5226 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5641,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z6815 u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z895,Z4462,(R (R Z7704 u64 64) u92 92),Z895⟩,⟨Z1752,Z5327,Z1752,Z1752⟩,⟨(R u49 Z2577 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7093,(R u1 Z18 1)⟩,⟨Z933,(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z7745 u122 122),Z933⟩,⟨(R u103 Z1808 103),(R (R Z5354 u38 38) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R Z5802 u38 38) u102 102),Z2628,Z2628⟩⟩,⟨⟨Z160,Z3719,Z7310,Z160⟩,⟨(R Z1116 u24 24),Z4698,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2047,(R Z5454 u96 96),Z2047,Z2047⟩,⟨(R Z2781 u102 102),Z6244,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u103 Z346 103),Z3884,(R (R Z7510 u24 24) u88 88),(R u103 Z346 103)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z4856 u96 96),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u44 Z2247 44),Z5566,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2969,(R Z6566 u64 64),Z2969,Z2969⟩⟩,⟨⟨Z551,Z4292,(R (R (R Z7639 u24 24) u88 88) u92 92),Z551⟩,⟨(R u29 Z1505 29),(R Z5258 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z5674 u38 38) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6843,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7158,(R u1 Z36 1)⟩,⟨Z980,(R (R Z4553 u38 38) u102 102),(R Z7790 u64 64),Z980⟩,⟨(R u44 Z1832 44),Z5377,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2664,Z5847,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z185 76),Z3765,(R (R Z7334 u24 24) u88 88),(R u76 Z185 76)⟩,⟨Z1146,Z4786,Z1146,Z1146⟩,⟨(R Z2082 u102 102),(R (R Z5476 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u103 Z2819 103),(R Z6406 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z392,(R (R Z4014 u38 38) u102 102),(R Z7536 u122 122),Z392⟩,⟨Z1404,Z4884,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z5596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,(R Z6704 u122 122),Z3034,Z3034⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5282 u38 38) u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R Z5710 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,(R (R Z6882 u64 64) u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7217,(R u65 Z68 65)⟩,⟨Z1009,(R (R Z4594 u38 38) u102 102),(R Z7842 u64 64),Z1009⟩,⟨Z1863,Z5404,Z1863,Z1863⟩,⟨Z2680,Z5990,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z255 14),Z3816,Z7360,(R u14 Z255 14)⟩,⟨(R Z1197 u88 88),Z4813,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z5512 u38 38) u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2869,(R (R Z6462 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z478 14),Z4214,(R (R Z7576 u24 24) u88 88),(R u14 Z478 14)⟩,⟨Z1428,Z5204,Z1428,Z1428⟩,⟨(R u45 Z2330 45),(R (R Z5618 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3062 44),(R (R Z6794 u24 24) u88 88),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4422,(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5736 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R (R (R Z6971 u24 24) u88 88) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z113,Z3639,(R (R Z7245 u92 92) u122 122),Z113⟩,⟨(R u29 Z1044 29),Z4649,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2011 103),Z5433,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2745,Z6086,Z2745,Z2745⟩⟩,⟨⟨Z308,Z3857,(R Z7490 u92 92),Z308⟩,⟨Z1307,Z4834,Z1307,Z1307⟩,⟨Z2205,(R Z5537 u96 96),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R Z6498 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z533 u12 12),Z4256,Z7606,(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z5231,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5648,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3158,(R (R Z6820 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z904,(R (R Z4478 u38 38) u102 102),(R Z7710 u92 92),Z904⟩,⟨(R Z1759 u102 102),(R (R Z5331 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2587 49),Z5768,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3427,Z7010,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R (R (R Z7107 u24 24) u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z942,(R Z4525 u96 96),(R Z7762 u64 64),Z942⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨Z2648,(R (R Z5807 u38 38) u102 102),Z2648,Z2648⟩⟩,⟨⟨(R Z165 u12 12),Z3730,(R Z7317 u122 122),(R Z165 u12 12)⟩,⟨(R Z1121 u24 24),Z4724,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z5459 u96 96),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R Z2785 u102 102),(R Z6252 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z357,Z3963,(R Z7516 u92 92),Z357⟩,⟨Z1368,Z4862,Z1368,Z1368⟩,⟨(R u44 Z2254 44),Z5570,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3000 63),Z6578,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z557,Z4314,(R (R Z7643 u24 24) u88 88),Z557⟩,⟨(R u29 Z1509 29),(R Z5263 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),(R (R Z5678 u38 38) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3307,(R Z6855 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R (R Z7176 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z986,Z4564,Z7804,Z986⟩,⟨(R u44 Z1836 44),(R (R Z5383 u38 38) u102 102),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z5855,Z2668,Z2668⟩⟩,⟨⟨Z194,Z3773,(R (R Z7339 u24 24) u88 88),Z194⟩,⟨Z1167,(R (R Z4790 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u45 Z2096 45),Z5489,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2832 103),Z6414,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,Z7555,(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),Z4891,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),(R Z5602 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u127 127),Z6722,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z741,Z4381,(R (R (R Z7664 u24 24) u88 88) u122 122),Z741⟩,⟨(R u93 Z1590 93),Z5294,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z5714 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R (R Z6905 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R Z7224 u122 122),Z87⟩,⟨(R Z1014 u24 24),(R (R Z4598 u38 38) u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1868 u108 108),Z5409,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2688 49),Z5998,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3824,Z7365,(R Z270 u38 38)⟩,⟨Z1254,(R (R Z4817 u38 38) u102 102),Z1254,Z1254⟩,⟨(R (R Z2183 u108 108) u122 122),Z5522,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z2877,(R (R Z6474 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z495,(R (R Z4220 u38 38) u102 102),(R Z7580 u92 92),Z495⟩,⟨(R Z1439 u12 12),(R (R Z5213 u38 38) u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5622 u38 38) u102 102),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u44 Z3072 44),(R Z6805 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4434 u38 38) u102 102),(R Z7689 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5317,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5741 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R (R Z6976 u24 24) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R Z7262 u122 122),(R u65 Z118 65)⟩,⟨Z1065,Z4660,Z1065,Z1065⟩,⟨(R u103 Z2016 103),Z5438,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2755 u38 38),(R (R Z6124 u24 24) u88 88),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R Z323 u39 39),Z3868,Z7496,(R Z323 u39 39)⟩,⟨Z1317,Z4839,Z1317,Z1317⟩,⟨Z2230,Z5544,Z2230,Z2230⟩,⟨(R u113 Z2934 113),(R (R Z6524 u92 92) u122 122),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4263,(R Z7611 u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1493 93),Z5240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z5657 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6825 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z920,Z4493,(R (R Z7724 u92 92) u122 122),Z920⟩,⟨(R Z1763 u102 102),Z5340,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2591 49),Z5774,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,Z7039,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R (R Z7112 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z960,(R Z4533 u96 96),Z7771,Z960⟩,⟨Z1822,(R Z5366 u96 96),Z1822,Z1822⟩,⟨Z2652,(R (R Z5812 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z175 76),Z3739,(R Z7321 u92 92),(R u76 Z175 76)⟩,⟨Z1138,(R Z4773 u96 96),Z1138,Z1138⟩,⟨(R u103 Z2061 103),(R (R Z5464 u38 38) u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z2792 63),(R Z6284 u122 122),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3989,(R (R Z7521 u64 64) u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z4866,Z1380,Z1380⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5579,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u63 Z3011 63),(R Z6598 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4333 u38 38) u102 102),(R (R (R Z7649 u24 24) u88 88) u122 122),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z5691,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3314 u96 96) u127 127),(R Z6860 u122 122),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7185 u122 122),(R u1 Z44 1)⟩,⟨Z992,Z4568,(R Z7809 u122 122),Z992⟩,⟨Z1847,(R (R Z5387 u38 38) u102 102),Z1847,Z1847⟩,⟨Z2672,Z5866,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7345 u92 92),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z4797,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2121 109),Z5494,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z6440 u122 122),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z441 65),Z4190,(R (R Z7565 u64 64) u122 122),(R u65 Z441 65)⟩,⟨Z1414,Z5193,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R Z5606 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u127 127),Z6740,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4388 u38 38) u102 102),(R (R Z7674 u24 24) u88 88),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5299,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R (R Z6947 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R (R Z7230 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1031,(R (R Z4603 u38 38) u102 102),Z1031,Z1031⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5421,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3829,Z7371,(R (R Z295 u78 78) u102 102)⟩,⟨Z1278,Z4823,Z1278,Z1278⟩,⟨(R Z2187 u122 122),Z5527,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2887,(R (R (R Z6482 u24 24) u88 88) u122 122),Z2887,Z2887⟩⟩,⟨⟨Z505,Z4232,(R (R Z7587 u64 64) u92 92),Z505⟩,⟨(R u29 Z1474 29),Z5220,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z5635,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3100 u92 92) u122 122),Z6809,(R (R Z3100 u92 92) u122 122),(R (R Z3100 u92 92) u122 122)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4452,(R Z7699 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u38 38),Z5322,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2558 113),(R Z5747 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R Z6984 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R Z7271 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4666,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2023 103),Z5444,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2760 u38 38),Z6182,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z332,Z3876,(R (R (R Z7501 u24 24) u88 88) u92 92),Z332⟩,⟨Z1327,Z4844,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z5548,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2953,Z6538,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z542 76),(R Z4271 u96 96),(R Z7622 u64 64),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),Z5245,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5661 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3206 u122 122),(R Z6830 u92 92),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z924,Z4501,(R (R Z7732 u64 64) u92 92),Z924⟩,⟨(R Z1788 u39 39),Z5345,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z5781,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R (R Z7056 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39714 ok39714)
