import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s31416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9297978763947629002798) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8707745983091911983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 13745036271621) (lf 774708755769425936) (lf 13745036271621) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 8265060158517142978576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 1130481580922486792) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 8707908119275567382548) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 117658348077123) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 9298122867041077215256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854691524) (lf 13959913552) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1693418338862825560) (lf 17181573200) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 1135002771930857512) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130537660177088582) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 8707908145663846449220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 1008893187614048272) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 90169349013516) (lf 15906676901) (lf 15906676901))) (node (node (lf 83572548509830) (lf 963859940119330832) (lf 83572548509830) (lf 83572548509830)) (node (lf 105564794618000) (lf 819738698689347608) (lf 105564794618000) (lf 105564794618000)) (node (lf 16040681615) (lf 1130533257969762312) (lf 16040681615) (lf 16040681615)) (node (lf 131407344877742) (lf 1153051257046138902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697043081) (lf 4832387112) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 918828892587393068) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 747687708499165220) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527037) (lf 17181818990) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462601) (lf 963870381587324982) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 138546787188776) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 140754334449752) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 9003074071839315427408) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 8264916043329066860560) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1153040261258608652) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 878301993096364056) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 6715398552731947221016) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 140747891376140) (lf 5436448785) (lf 5436448785)) (node (lf 8389566517) (lf 107764488110136) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876947) (lf 878301994438541356) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 1008905283181477940) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 1130531060959739942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304157438144) (lf 1153056755543883812) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 156136825651220) (lf 1008913531800387648) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 78074452492296) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 1153056760107286632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 9297969740255699828752) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 7896125303430559924288) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638249700) (lf 8707836058382994440206) (lf 15638249700) (lf 15638249700))) (node (node (lf 1215997189231337482) (lf 10940039208) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 134702591025301) (lf 7896026202248525037592) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 10403102742) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 134153572876356) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421443301511) (lf 95662344003630) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 963882481047224396) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866687640) (lf 1130538758749208632) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195149) (lf 9002983986652628320312) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7895891089861657165840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 8265006131814288850990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926082057) (lf 878297594512916496) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 9298167898639304491024) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 738675560167014408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 108861718052886) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 123158389833824) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 100066161770536) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269451923604) (lf 15570526312) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693417238545760312) (lf 134154915053656) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 963869282075574312) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130533262801600592) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1153035867104346182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 79169669365776) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 8265006135112823734324) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 114358605185036) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 12886327440) (lf 963853888912687128) (lf 12886327440) (lf 12886327440)) (node (lf 1071978771065159878) (lf 140747891343368) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726417) (lf 127554355527716) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675923) (lf 112163272884264) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 810743601041932334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 1044925283906158628) (lf 122610110881943) (lf 122610110881943)) (node (lf 9335178535360133824700) (lf 6789149506826970382372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119307280490633) (lf 1008913531129298998) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 1008923970718318632) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 1130538761970434152) (lf 778327) (lf 778327)) (node (lf 3408169) (lf 1153049062452035672) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7084333429808762830864) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 1008906378532159542) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 82472901722126) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 83567716098072) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 7895990173451506008088) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 10403086356) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 127555697705016) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147957909) (lf 918828892922937388) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 918834390145531958) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 1130538757541249062) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 8707800042780114944038) (lf 3293443) (lf 3293443))) (node (node (lf 122606218043535) (lf 112155286896707) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 7527091331768779194412) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1153002877594271752) (lf 141302345490641) (lf 141302345490641)) (lf 3277113))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 7896026197850478526480) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1153003977911222292) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 95668451655726) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 7527136356769936703512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564352149) (lf 1130517865746268182) (lf 14564352149) (lf 14564352149)) (node (lf 1112522164304265398) (lf 118760544075846) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 1135024764445753430) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1558297154291384394) (lf 1130517868833275972) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3375377) (lf 9003056044246666379320) (lf 3375377) (lf 3375377))) (node (node (lf 55528357437477) (lf 1008923975214694486) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575609) (lf 9298167914032467279916) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 774706006990356496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931077) (lf 7896125293534955274286) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 8707908112678497615880) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869319544422404) (lf 864780748316999696) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583343) (lf 810734804546256920) (lf 16040583343) (lf 16040583343)) (node (lf 14027415695) (lf 828747552714588168) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413930401964) (lf 129752439291926) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1225023080250851340) (lf 107213926793256) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505339063) (lf 117658348077096) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 15973179502) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 130857453863016) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 1135014320561684532) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 963870381587218472) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 140751448268880) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 1153049061244076102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 1134986279256391696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933703852103) (lf 1135006070465953844) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 130851279847436) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 86871619690520) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 6715389545532692463640) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065127054) (lf 16845471756) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 202317388120144) (lf 101166210285606) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12013723795) (lf 123151745310760) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 918829992099020846) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014103650366) (lf 8560118002699601379364) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972861642219094152) (lf 105557948653632) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107757) (lf 7084333445201925619756) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1130537662727225452) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 1153055659521900632) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 8264925050528321617936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135164195684672269221896) (lf 9298077847537477845046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 860263) (lf 114358739402766) (lf 860263) (lf 860263))) (node (node (lf 918813498284261508) (lf 918841536568459288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 1130504671472320532) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513980596) (lf 135252279214136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 918839887703670848) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 1130517868027969592) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 1153049059096592422) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459918) (lf 123151745351747) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 7527136367765052981292) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 91268592222216) (lf 141302345441489) (lf 141302345441489)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1135019264605519944) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 118757188632596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 105564056305728) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 918817891968155672) (lf 1499191) (lf 1499191)) (node (lf 16443482329) (lf 11141341222) (lf 16443482329) (lf 16443482329)) (node (lf 7986913337) (lf 134153707094086) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488007) (lf 1135014320159031342) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 1008900880973791272) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1130537660042870852) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 9076897063737167347768) (lf 3522833) (lf 3522833))) (node (node (lf 88255274414894044026257412) (lf 1135024762163740739) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 7527082325669036064814) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 864777999537930256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 9298122879135705120814) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 1153051256106614792) (lf 15638241477) (lf 15638241477))) (node (node (lf 684626317392527492) (lf 79169669586960) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953444525) (lf 963857191877132312) (lf 12953444525) (lf 12953444525)) (node (lf 16040845521) (lf 1130517864806744072) (lf 16040845521) (lf 16040845521)) (node (lf 909415) (lf 8707800033984021921814) (lf 909415) (lf 909415))) (node (node (lf 9731956873) (lf 100066497314856) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 810742501530304556) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 16510050422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088509751603462204) (lf 135255768875116) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10330573028832560988168) (lf 100060390514742) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056363) (lf 1008911876090232872) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1130534362850115672) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 1153040265822011472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 7084324422609508073488) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 9298167918430513791028) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1153029266142167052) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167521805) (lf 878296495538143256) (lf 5167521805) (lf 5167521805)) (node (lf 16308953267) (lf 7895981166252251250712) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1130517865075179532) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 130853024677926) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893651) (lf 783720904101576748) (lf 1677893651) (lf 1677893651)) (node (lf 3825655861) (lf 864790095105359924) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249042624) (lf 8707908128071660404772) (lf 17249042624) (lf 17249042624))) (node (node (lf 1302683) (lf 963875879145463872) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 9297942734051098345516) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 140754334679156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408175) (lf 1153051262549065832) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 810727102596153360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679563) (lf 918839882200711232) (lf 1679563) (lf 1679563)) (node (lf 7047028777) (lf 135249460641806) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401540) (lf 1008913529116033048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025331) (lf 9297969744653746339864) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 1130531059751780372) (lf 7718232147) (lf 7718232147)) (node (lf 974903) (lf 118760409858116) (lf 974903) (lf 974903))) (node (node (lf 84023517546404981246148614) (lf 878300895061114926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825541145) (lf 112160789856328) (lf 3825541145) (lf 3825541145)) (node (lf 15101272279) (lf 1130533261190987832) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 1153029269094957112) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 963882481382768716) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 918828887084433452) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 114358336749576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440961))) (node (node (node (lf 1122313) (lf 86871082819600) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 918813493921644560) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 8265105227498765598796) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 17181081620) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 13087522888) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 7896125281440327368728) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449493) (lf 13154607172) (lf 16443449493) (lf 16443449493)) (node (lf 7852597337) (lf 127557308317776) (lf 7852597337) (lf 7852597337))) (node (node (lf 7895918115861830975622) (lf 878307492533633076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 864786790262095912) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130522267014070342) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 8707800059272789360708) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631049378) (lf 684626310882066448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 819750794525327406) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 7084234350616960499728) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 864786790799114286) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349))) (node (node (lf 22541666230281) (lf 878296495001272336) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745452199) (lf 9298077826646756917264) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1153049057888632852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6420178585566483398790) (lf 117660831694934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104703966975552176150) (lf 9298167903037351002136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990910679371776148) (lf 16846028880) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1693418338862825528) (lf 127557845188696) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1253401) (lf 963869282075697204) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 819754091852234792) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 1153049061109858372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 1134993977180651536) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 864790089333997620) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 91268860657676) (lf 16443547845) (lf 16443547845))) (node (node (lf 83572548509828) (lf 963849490866397200) (lf 83572548509828) (lf 83572548509828)) (node (lf 12886327468) (lf 864774695634141208) (lf 12886327468) (lf 12886327468)) (node (lf 14966907023) (lf 1130534357481406472) (lf 14966907023) (lf 14966907023)) (node (lf 7449976937) (lf 91270471270436) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940557) (lf 13086818344) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 963864888861179948) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 1130494776941264932) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131196) (lf 135256305746036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119307280507017) (lf 963877534855512118) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 963882476215304232) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8707908156658962727000) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3195253) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 9297933711458680799248) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 9298023804341949300790) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1153049057351761932) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 864780748853870616) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 7084333434206809341976) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 10403037198) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781798452) (lf 108863999754296) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925139) (lf 864785697394393132) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 1135006072748081204) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371))) (node (node (lf 156136825651212) (lf 1135012667535679552) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 8707502788712033533960) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 1153055660864077932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 12684992677) (lf 7084369458605781860368) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908966) (lf 1153040261392826382) (lf 1908966) (lf 1908966))) (node (node (lf 1215997189231337478) (lf 13087522856) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702322458773) (lf 8264961083723387158552) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 16845553686) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 135253084520516) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985504407) (lf 107214061240366) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 1008918477321011276) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 140754334187576) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 9076770962947600744504) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 9298077842039919706156) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 135249057988616) (lf 1925349) (lf 1925349)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8264825971336519286800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 1153035862943596552) (lf 7315693637) (lf 7315693637))) (node (node (lf 79790579942186610048679940) (lf 810737552788455440) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745419407) (lf 86871619469336) (lf 11745419407) (lf 11745419407)) (node (lf 8707854107422429315212) (lf 1130493675550572552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 114359276273686) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 138549069316163) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669491) (lf 105563719991336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854576788) (lf 16846225512) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072827) (lf 135254426697816) (lf 2072827) (lf 2072827))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 1008905279020367912) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130534362313244752) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 8707836089169320017990) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 918813493921382416) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 9298023803242437673012) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 118756651761676) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 1134996725959720976) (lf 11476787339) (lf 11476787339)) (node (lf 12886311056) (lf 1008889885857480728) (lf 12886311056) (lf 12886311056)) (node (lf 999913480043151502) (lf 140754333794312) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 202317522370664) (lf 130852890460196) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10134659219) (lf 117658683621416) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 819750800296689710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130533259848810532) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652382) (lf 8560036937906308562980) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119309428007061) (lf 1135007172595253302) (lf 119309428007061) (lf 119309428007061)) (node (lf 499765) (lf 1135030259721961512) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 140753058881640) (lf 15101321431) (lf 15101321431)) (node (lf 3457321) (lf 8781713147352444665944) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 783705504831881232) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 1135007169977581622) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 91268994875406) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 107212584845336) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 8264925054926368129048) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 16845537300) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549861) (lf 129754720993336) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925125) (lf 918841537910636588) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 1008906382693105718) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 140754334040102) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 8707836071577133973542) (lf 3350935) (lf 3350935))) (node (node (lf 855771350710796430) (lf 112163272884296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 7896026213243641315372) (lf 516151) (lf 516151)) (node (lf 123709890961617) (lf 82472499068936) (lf 123709890961617) (lf 123709890961617)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 15906349229) (lf 8264961079325340647440) (lf 15906349229) (lf 15906349229)) (node (lf 100344237589254090412032012) (lf 9298167925027583557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 101165002326036) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 107214061944878) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 1130522263792844822) (lf 16443400389) (lf 16443400389)) (node (lf 135805122822326) (lf 127556637229126) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782161559) (lf 1008901980485607470) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717040857240) (lf 1135030262003892320) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 1130522266879852612) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 9076843020541638803512) (lf 3408145) (lf 3408145))) (node (node (lf 88253503491431971867082756) (lf 1008923970718318659) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744825) (lf 6715425586424339398702) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 8560027915313891016712) (lf 1925351) (lf 1925351)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652258) (lf 783713206245113872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369543813) (lf 8265060175009817395246) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 1153049057083326472) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209030) (lf 864770297789153296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040452239) (lf 864778000074801176) (lf 16040452239) (lf 16040452239)) (node (lf 14966988999) (lf 1130504670667014152) (lf 14966988999) (lf 14966988999)) (node (lf 9298226494919463764140) (lf 130851950936086) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080250851336) (lf 95668450738216) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107859607) (lf 123155906297896) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 16846274670) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585663037500) (lf 135255500439656) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1008906378532012072) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 1044953871208480856) (lf 761933) (lf 761933)) (node (lf 3227941) (lf 1153051260267364422) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 6420241635954756255760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 7896125296833490157620) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957195) (lf 107212988153880) (lf 1140957195) (lf 1140957195)) (node (lf 12148170899) (lf 7084324427007554584600) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 1130504670935449612) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 108862791794726) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 123158389325864) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 963865988372807726) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720439936224313406) (lf 1153022670682914852) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850667668) (lf 107215269199936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1024061) (lf 7527055302971760164908) (lf 1024061) (lf 1024061)) (node (lf 14967038111) (lf 140754334613612) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 1153056759033544792) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 9297942718657935556624) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527523827993837576) (lf 8265105215404137693238) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 860233) (lf 118756785979406) (lf 860233) (lf 860233))) (node (node (lf 7527046280383705464964) (lf 963853888912908312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 810731500642664472) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 1130512368053829652) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 17181376568) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1008913530458210348) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953443865) (lf 963875883977457728) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 1130522266074546232) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 1153051258119880742) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 123158389325896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191888) (lf 101164197019656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7896071233846752313360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1008923970718318664) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 105563720015936) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 963853888912949272) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 16845684774) (lf 14832836757) (lf 14832836757)) (node (lf 7986815065) (lf 135253218738246) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 819754099167117364) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 1135001672419213352) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1130538759554515012) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 1153056756886061112) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 1135030259721961539) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559289) (lf 7896017207143898185774) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 86871082860560) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 1153055654153191432) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 107212047974416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468561) (lf 1008893188150919192) (lf 11745468561) (lf 11745468561)) (node (lf 16040730767) (lf 1130522262853320712) (lf 16040730767) (lf 16040730767)) (node (lf 909359) (lf 1153035863883120662) (lf 909359) (lf 909359))) (node (node (lf 114908697059465) (lf 107214597963816) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 819749700785061932) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 16846340214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719085) (lf 17181802604) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330573028832560971784) (lf 918834390481076278) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056347) (lf 112155286896680) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130537661385048152) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 8707908152260916215888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 774698305577123856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 864791188845625398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8707800028486463782924) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 810737553325326360) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 8264916047727113371672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1130531059214909452) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 134151559610406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556974613) (lf 878297596391964716) (lf 3556974613) (lf 3556974613)) (node (lf 35737953558569) (lf 98966650290228) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304157438144) (lf 1153049058962374692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269907) (lf 963877535526600768) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 140754334695542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 1153052362060709992) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 7527082309176361648144) (lf 11611234469) (lf 11611234469)) (node (lf 1925323) (lf 963875879145504832) (lf 1925323) (lf 1925323)) (node (lf 15638249700) (lf 17181032462) (lf 15638249700) (lf 15638249700))) (node (node (lf 1171471) (lf 1134996726496591896) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 7084369463003828371480) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761491) (lf 1130533258775068692) (lf 1761491) (lf 1761491)) (node (lf 7986667575) (lf 127556503011396) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 819750800632234030) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94298575369917379513745432) (lf 117658348077128) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564384921) (lf 1071957876786708536) (lf 14564384921) (lf 14564384921)) (node (lf 3211529) (lf 1153030368606601272) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1008900880974020652) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 118756383326216) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3473729))) (node (node (node (lf 13745036271623) (lf 107212988088336) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 1008885487811231760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724033677) (lf 9298122895628379537484) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 8707800032884510294036) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911367) (lf 112161126072396) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 8265060162915189489688) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482309) (lf 16845930564) (lf 16443482309) (lf 16443482309)) (node (lf 7852597305) (lf 129756331606096) (lf 7852597305) (lf 7852597305))) (node (node (lf 7896026205551489900690) (lf 107214463893556) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 95662343831592) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 1153035866970128452) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 7527091332868290822190) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819)) (lf 3457353))))) (node (node (node (node (node (lf 155655) (lf 3539277) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 684626313029550096) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 7527136368864564609070) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 783715955024183312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 8265105194513416765456) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 10402988040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 1153051256911921172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 123156242350176) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 94568603549736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854691476) (lf 14496784472) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1693418338862694456) (lf 129756868477016) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 13745439023113) (lf 963877534721294388) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 864790088797028392) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130522267685158992) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1153051260133146692) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 774698303698042896) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 7527136372163099492404) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 1008895936393117712) (lf 1006739467) (lf 1006739467)) (node (lf 11678351504) (lf 83567715876888) (lf 11678351504) (lf 11678351504)) (node (lf 16040648847) (lf 1130537656016338952) (lf 16040648847) (lf 16040648847)) (node (lf 7449976913) (lf 101166076067876) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026940553) (lf 112155286634531) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 1008900885134966828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 828752501791981604) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345000124) (lf 17181868148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007063) (lf 1008906383028650038) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 1008918473160097832) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1130534363923857512) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 9003056061838852423768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 6641611572038928285712) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 918834384642572342) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1153051256375050252) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 864774695835664408) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 783709902878392344) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 1130531059349127182) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 114361557975096) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190661) (lf 864785690951942188) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 864791194616987702) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 8707691956389057855526) (lf 3187075) (lf 3187075))) (node (node (lf 1279072875734794252) (lf 1135014321366990912) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179345) (lf 81372987424776) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 1153056760509939822) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 11611185293) (lf 819734301850910736) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 9298077853035035983936) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908964) (lf 8707908115977032499214) (lf 1908964) (lf 1908964))) (node (node (lf 1215997189164187654) (lf 94568940027948) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 6936804533563976614036) (lf 9297978751853001097240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352197) (lf 1130494776001740822) (lf 14564352197) (lf 14564352197)) (node (lf 135805928259766) (lf 17181474884) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171548823) (lf 918829986596020270) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 1135019266887614540) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 1130512371275055172) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 8707908139066776682552) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 1135019264605519939) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 8265105209906579554348) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 17180983304) (lf 1990885) (lf 1990885)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 9297843639466133225488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 1008901980485648430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 8707836055084459556872) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 878300893047848976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 774706007527227416) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898083468) (lf 747682759421771784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 118757322850326) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 138551552622716) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 10603790376) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 15838961772) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 17181638744) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346057) (lf 1008913530995081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 100060390408232) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1130537660848177232) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 1153040265150922822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 963849490866176016) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 918833285130944564) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 1134986279256612880) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 1071971074081079438) (lf 1130484879725854732) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 202317522370640) (lf 135250937036836) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12013707411) (lf 117660831105064) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 864786796570476590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1071946881670430756) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 8707610890496253411364) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119309428007049) (lf 1135014320695902262) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 6641611587432091074604) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 140754334580840) (lf 1843423) (lf 1843423)) (node (lf 3309867) (lf 1153052360986968152) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 7527055287578597376016) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 7896125297933001785398) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 101164599672846) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 918823944382414872) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 9297942723055982067736) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 1130493676355878932) (lf 15101206733) (lf 15101206733)) (node (lf 139104664461493) (lf 130854232637496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810731505810817156) (lf 963864889196724268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638497305) (lf 1135007172259708982) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 1130511270958104632) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 1153040263003439142) (lf 3416479) (lf 3416479))) (node (node (lf 999886538786652302) (lf 117653516124227) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 8264961094718503436332) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 1153003977105915912) (lf 141302345474265) (lf 141302345474265)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 15906218125) (lf 9297978747454954586128) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 963882476215304264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 107762072190996) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 98966986539060) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161584277) (lf 11007123492) (lf 14161584277) (lf 14161584277)) (node (lf 7986913385) (lf 129755660517446) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488019) (lf 1008913530592428078) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897432) (lf 810742494416699432) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810643) (lf 1130531062973005892) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1153049060304551992) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 1008923977362178134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 7084360467899201519662) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 810734804009386000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 9298077843139431333934) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 8781713103371979554824) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209028) (lf 878307490117713936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 86871619731480) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730823) (lf 1130511267736879112) (lf 16040730823) (lf 16040730823)) (node (lf 1135037413527748780) (lf 135249997512726) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1225023080250834952) (lf 107214061027368) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669479) (lf 138549069316136) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 16375832692) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585662906428) (lf 17181769832) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48932092846089) (lf 864791188510081078) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 105557948629032) (lf 2056371) (lf 2056371)) (node (lf 1024093) (lf 1130531064315183192) (lf 1024093) (lf 1024093)) (node (lf 3260709) (lf 8560262142076933308496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 6641602564839673528336) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453641) (lf 8265060178308352278580) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 135249326424076) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140957189) (lf 89620398538776) (lf 1140957189) (lf 1140957189)) (node (lf 16308936883) (lf 774702703623634968) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 882790748511567884) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 114360350015526) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1008901984646594606) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 828753601303609382) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224555201) (lf 8707836070477622345764) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684850667656) (lf 918839888039215168) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 1130538762373087342) (lf 1826975) (lf 1826975)) (node (lf 3522861) (lf 8781713156148537688168) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 11068532857727317475340) (lf 6715425569931664982032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527527676485861384) (lf 9298122883533751631926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 860201) (lf 127552879132686) (lf 860201) (lf 860201))) (node (node (lf 918828891648401546) (lf 963877532842246168) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 1130517865612050452) (lf 123159329734800) (lf 123159329734800)) (node (lf 974963) (lf 108864805060676) (lf 974963) (lf 974963))) (node (node (lf 10256777027746147745798) (lf 1135001675037114412) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362543145) (lf 1008911880251244608) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 1044936279022436408) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 1153052357631524902) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 138546787188803) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 107761266884616) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 878285499884830736) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1135024762163740744) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501035) (lf 129752305074196) (lf 8389501035) (lf 8389501035))) (node (node (lf 96217938911371) (lf 107215269904448) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 1008889885857742872) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449541) (lf 12349300792) (lf 16443449541) (lf 16443449541)) (node (lf 7986815033) (lf 17181491270) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 878301994975412276) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 810743593928343592) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 140754334285892) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8707755023276515573828) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8264952088618760306734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 918821195066474512) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 7084369478396991160372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413))) (node (node (lf 79174032212100) (lf 918823943845543952) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953444497) (lf 1134993977717522456) (lf 12953444497) (lf 12953444497)) (node (lf 16040681671) (lf 1044920334828765192) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 1153040261929697302) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940559) (lf 105564055535656) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418967) (lf 864785697058848812) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 2097307) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653501) (lf 134156391448686) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122774184073) (lf 918834384642531382) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 117653516124200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810637) (lf 1130538760896692312) (lf 1810637) (lf 1810637)) (node (lf 3211559) (lf 1153049061915164752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 7527046280379342618640) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 7527136373262611120182) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 1153035863212032012) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167751181) (lf 878300893584719896) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 9297933715856727310360) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1130533258238197772) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 810742501865848876) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 918833290633904180) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 1130522264866586662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304157438144) (lf 1153051257985663012) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 1008911880586788928) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 810742495758942252) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 76974940848136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 9076897090125446414440) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 11611234445) (lf 7896017190651223769104) (lf 11611234445) (lf 11611234445)) (node (lf 1663115) (lf 1008911876090298432) (lf 1663115) (lf 1663115)) (node (lf 15638249700) (lf 1153022669206519822) (lf 15638249700) (lf 15638249700))) (node (node (lf 25839664226311) (lf 1134990677303123992) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716973625493) (lf 819738699897421848) (lf 101716973625493) (lf 101716973625493)) (node (lf 1990867) (lf 1130537656821645332) (lf 1990867) (lf 1990867)) (node (lf 7986896951) (lf 129755526299716) (lf 7986896951) (lf 7986896951))) (node (node (lf 87421443301523) (lf 864786796906020910) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 123155906297928) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1130534360702631992) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 1153035866164822072) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 1135001672419442732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214430691536) (lf 127552476479496) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3506497))) (node (node (node (lf 22541129293831) (lf 89619861667856) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328842320922066958) (lf 1134986279256653840) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1153035863748902932) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671480967) (lf 112160789856323) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 9298077831044803428376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832672917) (lf 13288824902) (lf 14832672917) (lf 14832672917)) (node (lf 7852466233) (lf 130855843250256) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026202252887867526) (lf 918833290969448500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371881738282) (lf 963865983540641832) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 1130533262130511942) (lf 1728715) (lf 1728715)) (node (lf 3293463) (lf 8707836088069808390212) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 8707691939896383438856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 7526956208386795044880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1153030365385375752) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 783705504496336912) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 9298122862643030704144) (lf 16040452267) (lf 16040452267)) (node (lf 8117504253868195217548) (lf 16845438984) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 101165136543766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 123155906297923) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 95668115193896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070428668052) (lf 16846094424) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1693418338057388088) (lf 130856380121176) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31337759301653) (lf 1008905279020367907) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 98960878764072) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130531063778312272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 8707800060372300988486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 783705503087001616) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 7896071253637961613364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 107761535320076) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 9597722763) (lf 9597722763)) (node (lf 105564794618000) (lf 918817891967893528) (lf 105564794618000) (lf 105564794618000)) (node (lf 16040845455) (lf 1130538755527983112) (lf 16040845455) (lf 16040845455)) (node (lf 7449944145) (lf 114360215797796) (lf 7449944145) (lf 7449944145))) (node (node (lf 936828446616682632) (lf 112161125400616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 1135001674701570092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 1130504672546062372) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513899808129212) (lf 17181884534) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094446217) (lf 1008906378532118582) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140541) (lf 1135019264605519912) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1130537662458789992) (lf 794719) (lf 794719)) (node (lf 3375401) (lf 9076843038133824847960) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 6715398548333900709904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 963870381587365942) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1153052355886694412) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 878307490654584856) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 7527055291976643887128) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1130533258372415502) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 118759604551736) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268876933) (lf 107213927022636) (lf 10268876933) (lf 10268876933)) (node (lf 35737953542185) (lf 100066161918006) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1130534359494672422) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1153022670817132582) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 112161125400648) (lf 105014031999119) (lf 105014031999119)) (node (lf 532543) (lf 7084369473998944649260) (lf 532543) (lf 532543)) (node (lf 141302345490649) (lf 8707529810309797806088) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506487) (lf 1153056760912593012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 15906218149) (lf 7527091316375616405520) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 82473304375316) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 107213927727148) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 864774696171208728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449555) (lf 1130511268676403222) (lf 16443449555) (lf 16443449555)) (node (lf 135805928128694) (lf 114362497499206) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615582834823) (lf 963865988708352046) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532897460) (lf 1008923974879150166) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 936856485035114564) (lf 778315) (lf 778315)) (node (lf 3293455) (lf 8781695115361749106744) (lf 3293455) (lf 3293455))) (node (node (lf 24741763391493) (lf 1135019269370642508) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223011896) (lf 9298122878036193493036) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 86871082598416) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609413) (lf 1135002771931070510) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 1153040260990173192) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 819744752043212816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226767) (lf 783713206781984792) (lf 12819226767) (lf 12819226767)) (node (lf 14027415751) (lf 1130494775062216712) (lf 14027415751) (lf 14027415751)) (node (lf 1067481769849749676) (lf 127553416003606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389073414974177288) (lf 94568939094056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015777091735) (lf 112160789856296) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 16846258284) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 1135006073083625524) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 918834384642424872) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 1130538760359821392) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 1008885487810969616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 1008905279020531764) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159822) (lf 10403020812) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 202317522337872) (lf 17181212708) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14161191059) (lf 123156241842216) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 95668115406894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1130534359360454692) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640521278) (lf 1153012775078117412) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 828746454143238280) (lf 105564055601216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 6715398563727063498796) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 1130534364192292972) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 9076897081329353392216) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 7895990169053459496976) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 8265060179407863906358) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 918817891968114712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93091568025198314593337380) (lf 6715425574329711493144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 1130494775867523092) (lf 14027432081) (lf 14027432081)) (node (lf 16980549813) (lf 134152767569976) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 105563720056896) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 1130512370469748792) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 8707908129171172032550) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 117660831105096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575607) (lf 864785691287486508) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 90169080578056) (lf 141302345474257) (lf 141302345474257)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 864770298124697616) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1008918473160097864) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 114359142055956) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 107214464598068) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9298023787849274884120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836805) (lf 16845668388) (lf 14832836805) (lf 14832836805)) (node (lf 7986913369) (lf 130855172161606) (lf 7986913369) (lf 7986913369))) (node (node (lf 118208171532435) (lf 1135002771931029550) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532881048) (lf 918828887084204072) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810635) (lf 1130533261996294212) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 1153051259327840312) (lf 3490065) (lf 3490065))) (node (node (lf 88255274414891845003001860) (lf 1135024764781297750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 810743595270570030) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 819742003264143376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9003074032256896827400) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 89619861930000) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781505959233624260750) (lf 918821195603345432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 1130512367248523272) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 17181098006) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 98966985670696) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 783720903766032428) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 16846323828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585126035516) (lf 130857722298476) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10330573028832560988180) (lf 878307492667850806) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1400987) (lf 918839882200645672) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 1130533263338471512) (lf 1843421) (lf 1843421)) (node (lf 3309861) (lf 8707836094666878156880) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 17181016076) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020038157) (lf 774708756306296856) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 7527046284777389129752) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 936833944040112140) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 138551552344104) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1135002774213197870) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1130504672680280102) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249042656) (lf 1153040262869221412) (lf 17249042656) (lf 17249042656))) (node (node (lf 972878684850651272) (lf 918839882200670272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130538762775740532) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 9003074085033454960744) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 7084360451406527102992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 130851414065166) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 1008889885857701912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 8264952076524132401176) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1130522263658627092) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 114362363281476) (lf 974935) (lf 974935))) (node (node (lf 10256777044238889312274) (lf 1135014320024813612) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4362543129) (lf 1135012669817847872) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1130531062167699512) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 1153056755678101542) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 138551552344136) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9298023798844391161900) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 108860778528776) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 89620802043920) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 9298023783451228373008) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510062301381) (lf 1135030259721961544) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 135249863294996) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671480971) (lf 10603790403) (lf 10671480971) (lf 10671480971)) (node (lf 30239992635415) (lf 1134990677303164952) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564237461) (lf 16845832248) (lf 14564237461) (lf 14564237461)) (node (lf 7986683961) (lf 118761215164496) (lf 7986683961) (lf 7986683961))) (node (node (lf 6715326495144419672198) (lf 864790095440904244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 819750793317302312) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130517868967493702) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 1153030369411907652) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 711652313672122384) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 963857191340261392) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 819754093060210740) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 81373255860236) (lf 15906676933) (lf 15906676933))) (node (node (lf 83572078723204) (lf 918841536031588368) (lf 83572078723204) (lf 83572078723204)) (node (lf 12953428113) (lf 810731499300388888) (lf 12953428113) (lf 12953428113)) (node (lf 13624729743) (lf 1130531058946473992) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 10939334696) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 94568603779116) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 2097403) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224522429) (lf 135255903092846) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101715094462613) (lf 963870386754863158) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 123151745351720) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 140751985139800) (lf 2072797) (lf 2072797)) (node (lf 3227943) (lf 8781713142954398154832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 7895981161854204739600) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7896071254737473241142) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8707836057283482812428) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 819744752580083736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 6641611576436974796824) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 1130537656284774412) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 17181229094) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 878300894926897196) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 963869286907691060) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 1044926383417786406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248813248) (lf 1153052357497307172) (lf 17248813248) (lf 17248813248))) (node (node (lf 156134677839884) (lf 1008911876090257472) (lf 156134677839884) (lf 156134677839884)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 1152998479547695112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424565) (lf 1153055660595642472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 15906218155) (lf 8264952072126085890064) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 1135012667535720512) (lf 1679437) (lf 1679437)) (node (lf 15638249700) (lf 8707800029585975410702) (lf 15638249700) (lf 15638249700))) (node (node (lf 9961448974183116652550) (lf 1135014318682636312) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 7527091320773662916632) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728659) (lf 140754333892628) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 130855037943876) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 864786790463569966) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 138549069316168) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 1130537659237564472) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 8560262128882793775160) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 1008918473160097859) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 7896125292435443646508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 40133315338247) (lf 107212047712272) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 7896125277042280857616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 9298167937122211463254) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1153040261795479572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 112163273556044) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 8265105198911463276568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443285653) (lf 16845946950) (lf 16443285653) (lf 16443285653)) (node (lf 7047159865) (lf 135253889826896) (lf 7047159865) (lf 7047159865))) (node (node (lf 7896026205551489900678) (lf 918841538447507508) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 1008901980485435432) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 1153040265016705092) (lf 3375385) (lf 3375385))) (node (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1153022668803866632) (lf 1876069) (lf 1876069)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p31416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dee41a877a85df134483542eb85de0e0417550e78b2e16ac2ea503180ee40c2872c1650b6614f2871c5ad0bb143868708c2b07622eea870c3a707420e8c5e2417f82fe39ac0c88ec682ff063c0ca8e7082f705fc00a817aa1bf437c8708ea9044e3b22870c22b045a3a9286fcddd1ba608a46e750dd9e4a3abc1668e78a1b7076c02281f6a1b30d641aa8ad0a1af1164255469582560532348c6950bc61a4286ac25721a721843d9c83d0f651ed63f087b483ff189c0ff44ed89da161a868c0a7019d433e35b86d0a19b1adc31186d0a19703dc012431186220c2c1ce50c98b2e175271dc0bb1c75431e1ea8324a18b1784861c5e30d4143062bc84aa9fcb3f9413f50bf8c3e407a0f6c1d50062093c0f650bd814e040a85dc5b10b0d424605380d28dd71c2c39d46e78dce17b4375500586fa424442c45dd837240142c345db8bba15ac2ed47d190e60df43f087d0a1730c0443687c5909e1f120e8c3d903a142de37286e3064614ea85ac3170a7542ce1e886a0a16316bc2ea48438fe2215c42142d785ae0532857c1df047e009284dc05721350fae1f5873e8fdf0bd410547458eb21d143f7841a8d77137435d4faf802e17f27b8c63908370fe420d429185221a827b1cf710df61be47b14f719ee21bfc7d750ad87f2018c20e48458d861e5441a8844a1570ac41ce50a985da0dba853c6f10dde3d7a852c1dd0c8e17f2851c79b0eb1428604787918f22427e42b875aa13b13942c34807a10e201a84dc3f90836023c84cc7ef10aa1d6284bc44d0866325a66ecd5f058e337283dc5fd0e1a1ae42c3506d8c3a1c6c345907b08fe13d483650958c761972849c34506ae30ea3a1c0070f1e21543a1509190d21f2a847c1d5205207c2846c3c507bd422e41185bca1130e941f0484d90be1c143a7c74f109910261fb8408a10f21543f750858ae61614243508385ea2e32840c1d503d941fe033809a89cf139c2c3507d80d612aa83dc61d0e361a34345871b0e6e41e61369042a0ef0b641ce50759a3234143798d088f270fdc302843f08111d8e3b18792a0e71164243507184be0e72837c4eb0b0d41b639b906b8b5a1752834c2c70c0e00d40f75067847a02ac08150658d9e1c9206cc1650b66074a06ac0d5001603627f6c3d71fd9394e72985bca0ab0f1482a50638d961b142fe50538dae1caa759c3b10cfe1c5a72ac5bf1ca70f8c727c82910561f720e7c1b9039d392e2c886791fb11c9e2d087268147076c01f862505be07f2050c0a300120282724c067014111c624b853a815302a423880d28f3316fc3c0c73104333f4c410407f909e1e0203dc05300aa015c028804f00f6393c7448eb30516077482e8eeb00fe192c77986f51d860c4c108407fa0ba3bac0ee906104323b0c19186f51de501f630381ec80f70434029805100f63a2c24b8e4880f7043402a8051009e01ec7288eb50516193482e903920c23be41918ec50dea3bfa03dc07d00f601fc02a8051009e392c326879920c2414c24b905d1ca63952829c64d20c21e6414590531ca7394c37f8e4ca0c30774830479988021e62829c1dd0c9a0a2c72a905320b141861898216a0a7414c10b505f89b614f227dc4eb09f6161a82ec1dd0c82085215cc2b90739416e2ce8488a0b3100431f8426a0af0ac41935055874e0f8a829c16b15491f2641a87c89c97125c725505187fe076c0268024a09f136c2c3504d8b3a161a3b9c8570ee5124e24784930a66161a825c627009a10523f5c81f0fd5412642b87908f3314b421346e98a561ba23a5c74b0f31411e01280af837a02ba822c28905060e72821c59908b2133424350418c421a3a81fc64b042d051e0a08147004940f62f986d0a07740b42df41d18b6a06e408081d0a073077432682188ec7211c3b147e9827a1fa43bac8350ee940de2cc8486a06b1c2c393503390ae1f92818c64d042d202e434880aa05f1e1441147b190ba1ec2816cfd51045204e4158812a0571d3c40747c7902620ac3e350298fd6207c3cb50278b42122a812c7bf109e1e1a811c3c7079a300a810c6c1075a1c5280fc66b0d19219e43386aca03b18f432d501b8c2e1b442f6865a8ccb178437246638cc6178433250198f16218a42dc6430dc91d3642d867b0e9a20e4358486790ce21a441b483b9ffe19ec43086ad0ea31d4441d4fff875e3ffa80bcfd310b140567ea900987564022809c1df03c20e72808c16b0361403e38583bf0d121ca2806c6550d5d402e10f8eaca01316543608714a00f1f5c3c2c85d0f091dbe7f983de8ea71d4c3b750058266073a3dec85d0f79400e20184050b0d3f5e7eb86b0a00304dc35e85049fff165433d87169ffb0ac47fdc23d07760e727fcc59503813fde1a586c107be3fd63898ff39faa1f5a3abc7571016146a5fcc3c507862fe27f8c5950e293fbe0a481b69fdb06e40b181ce9fd71e3c3cdc8550f353fa67e783e49fcf21cc3efc3df0eab1d543ef482f8e8a20bc2ef4fe58e6221bc3ddc83d0f753f8e1e887389fc309fc41b87b790d21eda7efc12b00493f760dc81d09fb7136c2824fd98d5a1c5c7ebc8391fab217442d4fd390d2219a7e8c3e31f9f219c43487d49f9b0e941f180b70fba070c3c5c7530f153f2e05b81c302220f9e3c2885d0ed50f961f3837107c9170e2c783a5038117062e185630b813f2619e83c307c9) (ReplayFast.packedGroup 6 0x4204814840aa383443410a81fd229607ea8dfc62703f9417e2d9905ea37b189c0fd51bb84ca07ea8dcc067034202628dbc03f03ed46d60348098a367025420551b18b6a073a8d7c041013946b623d84d4a35700e420551a98c5e089410447c38eb61d64824879b03de4204104820b07520b0411c83c90e8e1f0c18051a78b6e1cfa7e5c055044a44c214ac2951f9513ce1eb832889d313cc274512d80c244b28d2c5bd0f5a208a8d1c2b105c946863258214a33f13fc17340e3848a17f2070c5750afa12ba001c0e3000603828cec57b0b0a12aa8cdc5eb0d1546661e98856a32f18ec40e48079ee2201c265519584ea0a928c9c3f3055546463d1820ca31f0c240be518d8aaa1524504518ba10e3dc28c4c5990909461e0a181348f2700cc3c951458d6e45128c2c37f065d001e00380dea30701048c0c619082945fe1e981caa2fb00dc2a0517b87ae072a8bcc069013945de31e9120800f1d940035175a1f610728b9c06920a545c620a86230a0945be2d781cca2db187c8a3516b80d641628b4c4ad22cb18ec3f751558b6a0732895d033081543ce2d68560a1db15242aa8af2a16f191421347f78fee44023c9c4630f25429e30f8414a0db15d42be84aaa0cb16bc7ee479f81be1e7c1045053851a3f2e323821490d316b486b485d82f205f41eb88578b6a3f7242ac64d084d1c8630e8720909f062442a48478c9642da41ec06d21d920ce1d78fca89fb190c27e482b8cd641b2414c3ff22c9207e0329154903b185432e42d787f243ca096c12d05ad206e37690a680fb075403e48178e16419240ac5a920a507c60ea81f083d707540f541ef83aa07ba206c3f7081908360eb820c883b0fe420e420983ae0822103c1d7040d107e1fc841e8fc3110c895478d8fc21e323b8c7e10ee1200e41588288fa720ac401475f8fa61d7a3a4c81f0e911df640f877c8ecf207c3b34801907a20023fdc83d0ff51eae41e87aa8edb20f43b647bf909e1efa3d6c85d0f591d1e42e87468fff21743ff47cd90d21f323e0c8690f81202642388088ec3215c3b045df9066177a2b4c81d0ad11f3e40d85688f9b20542b447ad902e15a21bec7cf06f91d1e3e6837c84771eb411d40078e8e001a3a4c749000d459e2f9868ca223017488850e78ab2439a880c06322010cb6200832ca1fb10e487e41ff83b607fa35dc70d0d7507b630681ec9ee3018c7b840d983720362393c70b0e4d41a61149068826b06ec09a424783be091a10ac1dd0429084e0ee821283fb076c0fe41f983b607e20fdc1db03f508460ee82108ce31c3c33847258e161c92391c70b0e45109e20084268577078415d41f783b607da0e6c1b90399074e0dc81d2839706e40e547298e161ca27f8c3b31fe110561ff8414a07f01cc81f45378c9214da830c07320c1443e0ef910ea07301dc81c504b87fe412a807c5a1201d459623d8414a2c70e441c58326a2c300942f78214a2bf136c29c4e49823239228aec15d0049456e03481dd051608528acc45d0b0d455e2b784aea2ab046404c5153823209a2895c0372255454600d80cea29f1004295832ca29b15ac2b784aaa22b187c88a4ffb85523fec155514b87aa3ff23d2c7d30f494526183839ca28f116424451458c861b8a8a1c04121e11e662d38798a07f0774191903ea28315f42a1513f8b6a44f622c84a8842f077410b8215060e4112884c1dd221144ee80383dca25b0fe489644fda1ee1b8a276c4fd09d944e60eb82790411102e1fb840a8417075c105510f8cde443a89bc31306d91d163168744a26b041c04751338c5a106a818c1dd206144c60158191012144be07c8024a25b144420e512b87ee181420548198a2e203e2b4880f109e2062818c313206144263259108a25319b42c34535825206240ac45318a6a14c2893c7a50bbe1f4c41944e989d2161a251c4a30b0d14de20080750a6e109a874c05f21d115de2ce8504896311642c344ad895a15dc258483580ae06140948834a24b1164291483585f6145441a9100a24706a401e809e8f9721a43e5837c891b167424651218d6e1b8a20cc75f0fa61fe41fc8418a23f06a428550ff80c643fc880511d83ba40c288dc19d013d142e01e80988a0f141c2b6850aa1ff43fc3d247e58c2e425204ac7e510ae018c04a51198c821fba42ac0370252102c0ac87e30eef21543bb511587fe011c88a511788b212ba87cc12902b11fde87c87f6a22b120c20a5113890211d42c345318a62161a888c6310835443e142825f0156091a87ec05721f90c8618d8321073941c6187839c9063215c41885de8e431a2c347872120e144360ee8216a21718fc3f7c6190cc102563f88f708127075c02a86370fdd000604980010129442618a8216a20b0fdc8825107848a0e7284fd09f0fc94416017840aa207190432e510183ae18e410550618c82418287fc7d30ff23dc287ec3f90c6a143c20e4269835a028212ec26904ba0e7287dd0330fe143e640f87a290b7190c42d90f78be61a82294c26d0906034a291c5290a46161a2a0c3f70c1e102a29fc53f0aea150287ac55b20bd43ce31a851508391d7640f875ca1e3068c033809e865b1924035842686570cac1c4832ca1df185c330506983aa41a2876c17d02f60034078809a8f3f1e7c3b2c8470ec943ae0048178a1d3075c094818705e6082c41ac1590f42)) (q (ReplayFast.packedGroup 6 0xdba40fc81f013d4c5e0dd81bd262d4ce61c285730d221a3c30e8724903f01ac40f933523394cde678821f1a114cd609280a0a263099c952509fa13e44c28f7c62523dd1e5630882cd0f294cce30d865ea6634254259532f9fd64202996c42f08354cae02180cea6530484993c03b013942868509080a64b16142bd81bd0372040c14984a8a63f0a2c0379053263d4c8e10e808ea6430b74282479f84f218cc3cf531f8b0a15ec8ed84a8a63b087c753531b8b2a0ecc38b51db80ee476a98cc18d0a22426298bc5e70bd20092983c61f00824c1a97cd2f919f14c5620084a8a62706ec0de83ff0082009251dca79017a28ea988c0bd144940f681e868c8ec71d8c05f530f817a28ca986c04b0d29107602b841ca61706ec0dc852d02f14c2630f930788f21052982c057044e0654048530385ea2e0a97bd2f703d94c063128508a5ff28ec05c8bd8a5fb010401e8502a5f713d417652f999fa10b468452f78f2e1d7400052f58812427c04750f98a1a0bc4029818521f1359e2958328996f10042594cb5996e11942308cb4996f32dc2338d66902f167c1de8816a383193403b91c0a5e70b7c0fc52f1817a070a977c61f0c3a1402976c7c50fb14bae2c7922a82e705bc0b98024a5d3169c2c787aca5cf0ffc20184848d8f1b1c36685fca5cb169c93782190b794b8e1eb85b302ea073a970c3d702c6072a96fc5b302ca073296ec5b302ca073a96dc3d702e2072a96cc58f25a141be8378484a5af163c968902f0b794b562c792d125a740bc2df42598b8204443b8882c84ab09641ba8254a28316c48a084b2a5a30ebc05b81c2a59f116424552cd8fae0f7a796cded1e72089479652cb899e41ca759c58b246a3aca60fc34b067e307a389c6d918750b3e36083b10cf61c4c42f88610f7e1ecc16752c987be3f3e7e7872ea543166c95052c78c96084a962c58d20414b0e2718134a5830f4415252bf83ca0d3c32a83f31e614af601e809ca5770ee439a9202a57313342ea52b78abe175a95ac3b920694ace32a8ba0a5630ed41b183f4a55f01bc10852ad847219f4955c0bd04ad3eee32a8fbaa48b166c92252a989a2439a953c45d015d219e25e8866a54b18840fd52a38b2a19ec9488716a49704dc92552a18e6a40d287bc5ed21ed4a7e2c887168fa31b6415787d10e5d4a762cd87352489213636b884d1fe14a6e38292210e5d4a660398210a52f18840fc52158b2e4852167c1e504a60dec16752958db22cbc91792938d361cb2948c23910b221843db87b30ea209ec129821f0d554a3e0fc86250c421ca2946c23904ad4a2e2c88eb2a5131164242528786ee0b42942c42509594a0e2d585d8a50348a43eb526788ba499a107c20f218d49fe1e392578b52495a93ec6bd1fe149ee36b9279878e1cba93bc325064e05ac27e52759026146a919c8670d5a159c9198838a4e71a6c72552719fa649be2d3921ca4db04640575269818e49a2935c69b0e6149a60608024a4cf03a4057526585620ba2931c76f0e2949861ef87d39fe61c5a3e3c7c7060111a63e98468a4bf1954383525d8b2e0bba92ac3ad24a9496e3238212a4b31d5442952578dae1cba92ac2d10f7e217c38a52538caa1ac2928c7510d5d493e26d853aa49b10842fe524b8d7a0ba2924c20305fd491e36c8c46a48b134487152438aba41aa920c5970abe0bba91fc6550e0548f634d8866a47716b42eb52398b5a13442cb85d8a46f165c06584d3228d48d643188030b71219e4338730a4671ffc23652318b5e3fb2869c67b1ffe434c129522f879a2cba90cc3d9243148b62a485c0a45704ec0e052299faa4082913c56708d93f1636c8fc4a44b405c38a52238e0a48863a7886ca43f1b7c397521d87961b64397521b855e1f2a90ac5ab24291f3e3e78468a427484c235521981de419290bc5970bad48562ac85d6a42720043c44813902621c23e9c7d310c5484631281f8a41f2184400846ca41b1414280920b8096429a2f9c61d0da217cc3455209809207da903c61b03f148160fc81f70bc2002410a5203879e0d841fa509980aa10e431c809121321072900c03f03f53f7e0368fde86fb18e4104407b8c0e00b43ad875920921e6c03e81ef23520ea411c837c8003024403d800086fb18bc02a91a904160abc1e4827f0f760df28fbc4c123ed47fe082909a852b01bc14a51fd8c364252240c047090210528f9c02b23e547ee02281faa3f30fb41ce51f7812a10223c8c79103dd478e02491e2a357184c8d551f5801207f28f9c44508154706313804d23810b8e024862505c607f28f8c02f012144d60148051226947be16f81fca3db13bc8f5c48f23d3149429085868f2b1e540f751e784f246a28f2c6191053011c41447cf90021f3a251c49f0945478e30d91e185ba07f28efc2b10651477631982088eeb04f43ba87a0a14718cc02a810b04f2023c8518208a2570244895875a842f098c10b85e103fa07ec16a825b208a0e74186821084c7098c16d81f6a3b7193410a511184b60e72046c0512222426404651d980d2027a83fc1a320fd2a861798aa0a3af017c179820aa3ab18940fe51d38bc207ea8e8c63f0cc1473e065848ca39b05247ed51cb80ce068404f51c98c3607ea8d9c60f006e46ca85dc4db2175471e2ba85d4a38b1fb43a581eea387137c09a47958f2a1dd409e50298c26) (ReplayFast.packedGroup 6 0x4fac9fb93e883b30d541f240e58676269206cc7110e7a34749f893f50e221cf49f880d91da62c4c19d8b4a81b30e9c1e383e30fae0eec92583a701b20f1c1f187d71faa49f49ee87db0f561e1411e83bb049209d40f082b30b2a4f849a687170cd202c4059867304e607640f18767045e4eb408080e4845f02c413a80f501ca0cec9e9937708b2058482340e59cba041c072805b045d03661ec83c707c61f547e98b93243e2ea408080d8a7ef05949bb53f59a3e452a9f9d01926994fc608282a884831c3c120839ca6bb4d7413d515d82c245729f7c06501394fb61dd839d05ca07cc85753eba7022f929f4d38116494f9e9c08bcca19703f486553e5836e06cc033809ca7c702c482d53e18fae1f5492582ad0f9509de1bd827705fd44be07f912ea7bf04dc07dc59507664f640e040f581f603d29eec1f3028a0baa9edc2031d614f6680c8ff0a7af1ecc3c453d582920b929e5c35527954f4e8958c4ea7a344ac60953cf80e608529e6c357067e2b8a9e5c33f17254f2680383e2a78f058c9bb53c58fae0f929e1c2eb237a141a9e0c3c516694efe058934ca77b08dc1ce53bb9e423c543518f1a872f0e441c1839701c503d607a8024996f100c65b53b9839e17740be53b785ce0ba402481fa929f253c4a985fca76b19ec5f0467188b619c29d9d29f16c54ec61598024a75f49443ed53ad93520cec49953ab876216549c090190e2d4ea63eb878527014e9e35e82eca74b167424240e3a026038c1ce53a3808a47229cfc3c5273d4e8680383e4a73f0f0c5ff539d873a404c12085fca62b100c98a539ba2562e9298ed31d1e9144461dd82d522214e660348210a72f0dec13d40ab8156091a9cacd1d22954e4e16a839ca72304dc35e8506a71f1f5c9c6c78522554e2e06d8fdca7130f5c1ce51bb808a46ea9c3c75526c14a7e33c929ea70b195478a53838292141a9c0c59525a14dfe7ff859520324b429bec67b1e354dee1c88272a67309cc11e82a8a65b16c4257523d879a48f28fbc4c723ed434e1d990d2860b10b418251a9806a46a23cfc05b0f3d4c1621c9304a5ef00c497b526b879a49aa8b6c45922d948ae3089338a3cf015c99642cf869e0b3a8c7c3ab2455000601480009f97113c7e550ed80aa479a814c039205104c6098918e8a53011c294423b8aa243b20ecc1d904754de61d792f0a43f0f2c90f53698b5a4da22e9c5ad0ba54d361d9934ca69716649a54c9182463242979c62525e50df6031837ca61701d498542d780c20b5a7fbc3d320c93d8e1d38ff69ec33d8c37686f50de63d829bbc5b526cd46f602691bca5430ee4950485580ee21520ffc04d03fd4dd61e992dca6e7162c25e85bea5e3164c97852b78b5e4ada9b8c59307c2401c978536f8b1e0eac2aa85bd205e4baa925c3b30b2a1e147ea81c124963fc29b6c3bd02921b3c174521f8b52487a9b5c5a9078e1b5c7e79360a6d3116426684aea257164c895536787b204040e953658b4e16f28b6d16d090d4d8e2d2858f0b794d861ab83e4a6bf05d48bd45d38b3213342e9535d9fa61cb417c87caa6b703c409353598b6a4d5e0788fdca6ab16f49a9c2190e5d4d461e3923ca69f058c1eb8324a69b16540e1534b88b213342445349817231629a3c4c1022142f685e84aea68b1a24393512b8172070a85ed0bd00e212a223fc47308fe161a182c02f0c0a44ac316802f0c0a153c8ba840a86070c141bb8302a3530b3409e518380aa46a28b5c041013d12c68b585b12306167426d84b0a68716749a0c45921754cfe2e88736a67b32bc0838cc2a6730b340f74d299a1a099c3108385072634a417481f8a63f33e4682842b19f947160dd81bd1246247c01245418c2600e42a082cd23893ebe00c8faea07740ec38b519788f2412a138c04504e1442638d8d3587e61ce2694c049226134860269130993b3454686481fa63e01bc40f4c9184da11f406a481f823a207a646cd35193a32341118c90991334846448c8d04363242692cd292672327268ad33d232e349431082670cc63424112822d19e233d488492f31a321bb468a4d259a4a465a99ed197001244c469251978bc632126aac3f31a3934fe67a822d1a1134d68cb8d549a4b198c69f4d219a4a089c1108d209a4b34d410e8d249a7f33b41158d089a534cf469f821d1a514cf6112822b1a4135566aa82251a694ce6646821f1911465e11682211a7d42a60b581b2903f06f40dc828b02051a0e0ce809884e3188413881fa8bc71a0c2f1910319e1178e2f18cf50436207a83ad0750452088c69050759a4a087c69a46838bc633d46848229103d178e2f181ad0d0642a488490752207185488150a98cc642a2341c06500d201ac34190a9a66e207e2f98cec8d0715ec2c29197096517ce01f91308bc7207c0138041007e00ec01e90a90bc617ac99c82490d061a046578ced19f2184c99a8d010be607c43cb87eb0f26197c68445f399920af416685f31a294ce640f803b007a010499a85850ae6121c34885811a3a1c6c28450a9903e42a42c280410ae600ec01e9335090e00fc1c2839326720fcc348836f0e360bb299dc6150d1d42a6050881f007600f401f80410b0a15cc092829f090e4cec2f0868b21521c6c40b836ea1530e141c990a8a677207c01e803f070a0e4c99d861d21514cee1c283930d1642a400780110d8e))) (q (q (ReplayFast.packedGroup 6 0xd640cc544b8ac61cc2a24d1db095950ee63f935f18ad50b62da8fec90af036c42b54199fa626a2a09c78b10e14fa67e99428a79b4f649c04e5da7ae094238cc78d0e3137d672e8b6a9be702dc5f44de79be6379c1148df4a69f15fc2b88502a67b06bc2ad818083eb51346e98eb1044a3b22040c1f527f20202949c4d51e0148ce26083cd0d3648ca93bc3e7022946d639f9344a0cf4f342b78b98841f087c758416782ce083a4d4c3c9252507d60fa808107e6205a42dc69b1e210b561dd82d528d507d614c89a901021c2c1dd81f515562c4c0dc83d310b60ac41ce825b0d9e0b9a42dcb7f0d362e4c36c83451da2216c766505d87a60fd20fac9a901021c2c1dd810503ea06e41e9906724ee46d4158905d073a5144758825b28aa374a8dac56f236a374c0418ae304061a6ca3c8eb0a4ef46c4a0980670722506c04c81f3007a4fa28dad41917fd419ea1681f48adf0d0c1ac8ae283eb26a4040870b077604142b783ed24ee0ac40fa91b52876437c12d8265073a207c99e8c8483eb0ac41dd8105064e51bca0981f519ea419c6e9825d020e38920fad44f03ea513293bd45324b64e64a2f456f87760fd40408389079e516481c925b255e4e64a1d90df04ce15bc95a50af8c8e1a824d4c081020a42bc1e989a912661c2c1dd81b92026500436793dc93531c2c1dd81b920264b7493b934f13522ffc62986e70d36195436b8f131e3e1f94a24534f856241749a75277a5ba0bc437386d906863b42857d44b28f60fb45a58b130562020438583bb020a242459a90af0d361954a1d8f111a12191c120c2410d4142be158946f24ee059c0af945d215d51eea2583bb24062d2aa1dc641287551e692d8ecca8972c4ca0cc2f106864fc636c86551da23b2431e944b0dc9020604093f107a250641ec8b54a8eb0ecc89553df8d7a4f7a9f8d47527e151de1d98ff8a8eb02041f48081079e0f4c5a58b1307da51d2a39c2031d7d0206040941928e62d52a3ac3431da5020614c8080a8e7074404054718dae314aa37c2b106494e9e1d993a6a8db06246e4471990ca1c62a35c261073951a60e7806d1fb9519e42c8fd3243d519686581ca8adf15ac2b784b2a87719741dd943a83eb07d480e54458e763c32a0dc03b01350206a2280812832506ca32831323622d52a32c211255e01cc0e58b54a8370d741f9821304224abc320807303963c5432a8b12840b506c6fc4081a88a02041ae93f081030204a22810505520fcc68e83f31d7e347c8888eaf043e07ae3318f1481035114a0c8249057a2e641b183f315563afc68e8d1f22223abca318de5010a02040f5878f210e2c4c5c99439040a3f742d986e6840b2e4ca1c8b7f172608145bf86e70d361434790841d094a3bd2a31c105014150ee0fa861705cd34fe69f8c84a0bb0ac482e943aa8c3192c0378214a0bb06e415883bb02c605c4a09905d21be096c1ce8c8719ee08b4685545fa8be2b2c5ff80830682374aa2fcb4b15361a6c1a08ecca8bb06f46788d11020609e46615459a8b22d2aa2dc065013a002c0815459a85e2cd2a2bc4c70ca61abaa29cb4b166a514c75883411535515610e8ea4a8a7080c5a55451a89e096c1ce8c87044233caa27d44f044e0884751544f9ba2086c6e7544da89a088c1108ddca89b3adc1168dd09e0f3c1478386a31e05512e2f2865ca8934f74a00544785660e72a22d3f10776510e39b83f4a85f080ca1754138776019ca098098a8830ac4a1fc16328764d3aa00c5b5039e50047ee543d84523a8aa1dc3290c96085403781caa36b0eec8da941383e6504aa1cc6d91e4d50de3508f20a86b19e4631543380ce05f2181c7c5060550c608986af27db1dc442050af87760e749f68145215d419e67a8e4d073a01b4833542f86863ac2a16c3d307760fd2a0cc3db283150ae6098203189d50a62d4926aa84f053c0e75425810a155c0cd541da4b65072a11c59108ca1c5aa10c0732281507e15682e4a83b40e495784aca83737c410f8e12a833041439e8d1d1a3e50648a582a8a833036439e93cd06da3b4aa0bc65301214e9e7fc8ff1026e4e9aa0ad2e315fd504e01e82e4a823020c0438af4a81f1d04769540d874a0f8aa05c3a70e291bae3758d1ea813041415540d9a7f20362a03c33b16e150168658fdca807167c39453f58e7e3b4a9e9c3a527a54a4e36c929284ef09dc396537b8b622152279c3bb26f60b9206cc0d9074a0f1c2798be907c61f543eb8fd30f0a495c0a492d118fe158c397855b0db2315c854c35f215113ce39d80d91a3a0e942798c1b28064fd462b5403878e0cfc1f087d51fa6495c63f93f716d513ce1d283c707c61f547e9925716d631fc0b292930da61b6462b82b106be13caa00c15d21954a1634f8025225e4a129ffc4c118f119c61228670a7fb4f2489553fb86be4db6158936ca7f31cfc40b53eb8d7a1c0a129c6730e36094c0f182e6a75b167c1de93aca7d30eec139871b05d54f86367900ea7670e9489553ad8d9e1ca206cc0d90e221cec1af93f1275a07445a553ad86620e9c1e383e10faa3f4c90f87d71faa34740e88b671a3e4d0c9d95047834a073a72ed37f16492696121839c845f12b488e829681b303649f883a7078e08bc1f187d70f0a4f1c9f4422f81b208bc9f846698ada15f4245422f878e0e9c1f187d50fae3f4c3c293e7243e) (ReplayFast.packedGroup 6 0x136c2ad859d0a0a140c86690e4a7370ecc9cd5485869244ec8c7539b90d621cc3efc9870fbd0ab61568b9329d62eac36c808117160ce41578b7f079a0eac1e98251076e1a6c4d4827710da1e0c3e2939b06024d140a783f3039e16c4a4242ada93a50b4156549d96fe1a6c1f992e329e63c82156c08117162dfc55583510d364b8ca4e8ba884f70dec156827aa9d702045c594ef17260abc1d58b7f20120ce4a7554f3975213f4a78c6d71e4d53be5bf859501022e2c9718ba9285221ac3c2918f285a2aaaa55d413225551960dc870b0b6a168422c85872006403c34484df09d6409c06680c529565192a76c5e10d4153ae13b8858a9d3054420754e7a85231fa13bc6d904ed53962ca89a4a9c7306c4d48c56a07b0f1c81e54e18faa3f4c92b50f58b6643d2a6fc34b06a22bb2a6ec34b16a9535633986aa84a3094458954cb8ce64ad2128c1d104a1532631f85fc84a3094458954c398520d5c56b548f9fa649aa128c251291d4f5e06d935ea5e34a349eb92f084a309445b85485a90a3b32a5ac6732953167c95a549d9d9a1b5ca42c4fd1da109461e98081016e2e2c5bf8239079a09429c5c5a3271551c61e683cb17fd094612887b90d36215c13f54098ce619f43938c3485830ee41fa4251875e1e143d88747037e0b0412853a99a3e34749a1532b87664ea28b5d49d0f0d42e61e390150fae40f61a583e0930f0ecc995474989be137415d427b864e080413d4677a43e5212207c3cb0dbe42e490f42818c3a40f20f8c61b03f903768048b40816b0d3c5e140b3817230d42ce80b3016a02c44c589870766165406d80dd02121d247ec879708b2072c339867703e2122c0b8916b081e10440fe8df084fb0a041bc827ca7b340249ded01724ad4ede040937f17854e06339848ca6db1e344329008a67b05ac2d890f4934b2694804532b8f0a3f547fc82cb1fe144962ca9124a4ab0b347f851bf855e21ac43687bd0f8a1d3c168830103121c12892d18f27022aea883c03d02993976a3a9019253d37d602691be934b218c3c5918e8e33003400a809888fb165492a420f8b2a0ecc38c934c81b3083c764408181b20204082847d06ba0aaa23ec10501020aac0408df501b20ac423e85a10d9b1b3c9db447d9bea0ef49de80d907aa0fd4366810501021c2c158847d2952530c65794d52026441c1ce9045050e0c9c71889a50b3e4eda4d2c71b0d8e38bc31e86a31c591b366fa936d01b111f623e80cf037a269223ec04500860b9206cd3bd03a20362117c6d928e10366a0480d929ba0fcc0408df5077a1c942d094a681b308bc06c8081296a2c9405b8e24845f02041178df5077a041406a85a129ba0fcc392422fa9ba4ef41e880d9296a4f646fa83bd0e1633d480993bd0102041406a94cd134a43442d08391056a1ca4342847d295e08ba06cc6cd1cba03640408bd5016e1cfc71b4e5d9bea0ef4385808106c6537472e85a10e524edc1c982b302924d0c1759131007e00240c081ae9cbb37d49d694dd06c602046fa94a9077a4ef41e894c30e16532c3668caf1cba0acc0a482eb237a44c401f850700124cf2366c6cd01b22d52366cdf5077a020408283630d9a06f41c9932a8d9b37d49de83d106c60ef4082808101aa168438589a505661b34a648009028a00ec0db81af224a0602366c10501024ef46fa870b077a0f441b189a5056a404c06a85a1299a1b343948685295d1b360408105299a37d49de86cd295d53260828df50102033c00990d1277a1c2c1de83d106c6269415a8391202603542d08297221a1784a6e872908fa5322a6ec6cf1be926964d2932aa9b716d480154d98cda12caa6bca9b01062c4a9dbc3bd276e1ca2a6ac8d906b224caa69c2e900920b9a995d32b23f55346009800901a5533e3738f72a99b007c00880cea9972f341a18b70a2f300ec8bc54c9a1a2033c117801f295d37d69de81d11be9529e08280d52952529aa63c59d091615f428454c5a92e00fc1725409810250229d4d3a9290d37d60408df4a987041406a94a91c4953063488f1a9bf3088c6fc54bf8aca146aa5ec3c307b9185e30d861705d552ee0a88b66a9733f9c39852a784864a9aa5bc45b217552d62b78b93068a2aaaa4bc2e5292e07eaa59c6210d191cce36f8732a963504c39851078e1e441aa57c69d0d3e17f2a56c5eb0d1952ae0b8816d00494f66021804505d5413e9ec934c9ba316748274dcf9bba374410f8dcea8bb517456554a9816e02e45f054a787e638daa48d4911605529655d808316e1506e8d880672835528e92b8afe9027204c28b54a189c6161aa02c5b520065012a4fc3a307c5527603f8196a49b12bc256845b2499526e4ee89e10049526680b9428a3f7525c8fd82e4a92f0b9431282e8a92b0f5c193549380ea05f29c4c2b127114ede1738621276d52460418baaa91f041415353bd810204141524e5da77a3972a46c70b2685522e06a8e2ea9134f5c12b544ba8961c5a9aec3cd0f6e4d72a37c17528dd521e1e383e282ef01b40bb4e5d875e0b9c17481e3026e397213bc3c91fa61f0413b87caa90b4d0c5f24e5d9cba06faa41c0650131520602390d0a8ff16cc0e9547d8b52146aa3dcff307c551e67f98ff0a8d71a6c7f2c3cd1fc9517e1e6869b04fd51760418b7ea8b30f4c7ee545588b24e92a29c4c70229514632986b0a89b)) (q (ReplayFast.packedGroup 6 0x3cac1108deaa823051409f90caa81315542a88aa4a25f04fc0a2912ea7cf1634a0553d189b642ec247853aa763404c9d8839ca76f200c2df539b874e51eca0553978a922ae22bec57d09654d5e40185c0a5e303c496f52c181e24b82951c4590196133c82d524989725142803d379200e527a7f3c3c71fce495a3d7c7af251948fe1eb9358a37302f433e92f0a3633a949038ec8a18752fc8104f3fa1863cfc7fc8b40a24b1a6c1d792a2a20721ac93550dd8ae6532c64e47afa91e1eba79fd0dd21860a7c14e8ff9077253ec5898b25166a079434d86551e7e405c79d50dda1863fe414f829d16262c9459a8b6b03ca434e11c90d2a19b19f405e8254a18700145178a5f21860a6452081e5219a53f454450cd94be28bc1678a40a1870014528869b145e195478a8f21202f425431d90c2a02b49ac80b929e88fb1b0423e4ff98b6a0f4c9ab4ff3855e53ba648cc9116953ebe31286d08ea753743a985fc9c8b1dc40bb4df3a86a31aa648d4bb153520fea6f94c28ee3006c00a81028ea73ebc00f81028617080c1a1939724910c1e108939900e606ba160c59f0a01055e7f3921e81bb488438340b58b6a509a059c1d10549001600280b301022d02059c081000a2e2c05a80b301024d1461a80dd185204e61e393fc81bb02049a28c3527a213041df8c9115ae020c08a8771108252d492940b3800a02d408282c1076e324414c808117162b5c0418bf50d3602cc61082031d7e37948b98f20816702045fa83d3049202cc2638c2e8167020461c8ad71716020c1d9900d107220fc3c2875327363fe408981390165001672280dd016a020408282a9047a37cc1df81571da60d9c76982751a3e060c68e82f107aa0e74184830b060e3a5c7938ebf00be18dc10687a10ef61b5c0024df381ba37cc0408ff282af0d3c0ab4e4582ae041405094111bc937ce06e81050583074415440dd816a0a640ab80b5076e0b0464880dd268a2d8c6f98087181a13040ab869b075644ac32a92510f1137ce26083ab017249dc8954c9187a637cc1fa42c1816a03749a283b705320b04a3194d71bc90b060ab808107a641741b592e305823794a2e808307560f3457d94ab29450b069718105283646c471b831729e24f4a06ec0b505320b0405a83b70102324419883611be62dac5a58b3501ba53cc42c4df386c20f4c9ba90cd18a61b9ca784c9182ae0fd49018ed307a60cd45a542c1816a0a641608b6b0b2a4db48c78a9a8583055c05a83b7010204141e983f506d64b8c1608de52922020ca2e900929322bfa160c36b23620c4c8dc8ebf007a00fc86e8eaf043e0b0230ac3d3236109461e58250816b02d40f4c10507b60aaa0f3d211252e436c0ff9209298d02d604080b5185202045e18b8b020a4edc61c80b7077253eca048df30caa3c547578e37220618540f381e901aa32442418ebf0cba3c04772863f23ee3bd26f9c72701aa3912160d01b1e2904b696083f4816b041415581571be6195480a83b9025a2f3436c80b5294e3c5479387270d0a407205ac08102ae37cc05a8ed2825b37cc80a83b902ae195404083cf05820d84a528abb0276529c78a8de51cf21c9c342803d220640740968695065d0b066f982c1202b02040ab80b517d21b0480a90091096218c91f878b0db24f9c89283611da537ce0ab808103ca37cca7ec3b91d5e53ee90892970e4537ce0ab81e501023abca7d929726fa37caa7dce3721b63aba055c66f015553e606d93b4a9ef05d49bb512783ae449c10354f584da0a9aa79c3ad268141ee324907aa9df08e41d48746a76b135499642d1866e0b4280fd01f0cd653b263ed3b518fa19f45f453b58cf24ed29a2c3bf26894bb61a493a1231d0bfe15783c3297a4bb417f54eb877e0e7292ad2551ff1539e310868aa9c7194c77c54dd803a005c081521b8792486aa5cc1370a114096812918ea8e30ecc72e5157866652f20abc15703a22c4a7f9cb4116aa53745b583ab078e0f847f980dc8ad715ac8ab5439878e52e29e9c0b918f14f4605c8c34a7374d3461c5281a7361cc2866d43921734b7437347338b2a52120abc15716250ab61d0903c84a316a4399415b8b2a4a0482a4157855a09440ab815b0372020485c90cd17ea30849c7c3a5236b0cfc87294bca19b51c41df83a1219a2ffc19994bd0fae1e148da93d0a19b0e84385938f07c616843ea8fd307420d2ca1490cd26830abc13b50cda682314a85cc3bf010230246148c4107560abc19c82770f0644ac8da8c6282b70ab4040815b219a42e45fa538f87420f8c3ea87d70f0a4f4c157833304ed4336156815b02ae02048668c3918424154872d4190fa943360ab9471055a056c1d083e30fae3f543ea8fd32012538a0add0cd1811055e156873f21c900160ad800502ad43961568251010243941df934529ce2fd46048c1307564e3c81e54e7855a094487283cd077e4d1404094e7185230d49fec3a527f9539e1e683bf268a0eaca7383e30faa1f5c7e98785225650a49718c78a9cf0eac1df934518c644ac3c18fd328524b8c63350e5855a02048728bf5181242e660d83a52171439686683cd01020e941f187d51fa64394a14949da5c630da872c3cd219a0e941f187d71faa1f547e992e32012539a866c081185231ac1d590090b2a21644318fd30f1650a48958ff9231e319c631813715da) (q (ReplayFast.packedGroup 6 0x43c48918134990313d46414093990255d46dd8d6d2096024c690c5830ae23484a9c8488812736ecaba8c811ada15e420081db0ae21c3c2c1839b0c4e41ec6d494fb1a8237d4aa58d9501261bbc6d34093857a0b8c16f8cd91aae06441108092aa9736ecaba933f8e164cfc6d64dbb99021134227870b2ad236ec37a86ed2a963ebc6c68d9b267e36e26ddc5790802076c2b8870f0b060e6c313907b0e1636746c7933f1b7555a63868d6b1ae255a46b94d718dea1bb46a68faf1ae1556e6408c952a92191465195752ab6327a640c4010e1e1c340ed8c810bfa10940ed870d0e1e100464085fd0c8a55dc21f8443088e55ecabfd55b194555ee0ed840107320e542bf803f1bd607ecabd90f1224604d4012926924cd55ee0928d849907448c0d682e8990355dc21f8443088e101c3128c811932555c6c6803f00d6027c0d686fb1aa1320631286210c0a0fdc24b957b009e01d403b806b1906323c64d8ca1194a320431784951946199c13c85df2ada329a2efc1d70d660bec2ef957d8f4a0832abdc5e1084e1894abc8c9b194a14ac3768ca6aaf304946f555779a1655d60ed861b29911ba638686490dd1359e88e8d6710a955ce68b86fb19ed53ee387870d080253ea20cc419012155be297956eaae340cc882556f8e1a192c371556d8e1a55a2ab5c42d22f955a6324852b0dc544163029104aacf111c6b45105888e44127d7c70d0e160b7c7d747f78e1a1b8c372850d05e21fdaab2d09315ba0cfc5734c1f983e30ec19c8c228fef1fdc85654c98e1e1c3420094c8a123011413281172121558e3878583073615e42b88d731aca100483d55618df6366aaafd4b31af955763518f18aa971bb4aa584f51abd1f26014810d011d1e86385933f2a950d6e23384088127024c3d087c905ea1c2c1ad83db0e7236b2a59c70f0e1652caaadc70f0e161a8c65094b384ce52ca8f8c44723e1556636b8bfc93471b5c4d15557aaae35ac21f8d84aa87354c21b8d4e9b6f550c6b086fb1b6d550e37a9542aaaf110c2248d68aaab363caa9c6f51aa1554637a8d4caa8b358c37a8dbaaa835514aa0554f99f610b467f554daa9a10cc21f8d64aa9b35dc2168d68aa8355046a955478ae215fcaa3554b8dea1bcc6a9483d8a5a068c41e55498e1e1c340ed83ff0c4e17f2aa3c6250a01551637f86f31ac1550e3768d5eaa831bd46ce53079b2e4c1c6c255278772549a6f4c0691bd154fe25e8679207554f633e867b15053a8e6e7822b044a3a8a378c3c70b1a1bc2a9dc69b0f3152f61d8867b2075446e19f94bca11f16bc1e981cea09b116482646138c26423a497c067007a446a072c92f01ca26f2991c02d264554e613291bca15b18e485655379d4a3ac410e8dd2aa6b4f242e14fcf878e16a47e79490aa67167424553b7a76e49e2a98c5970a0154be2d5924ea64f53f4993552da7de12ca9a9c5a726a5423e847840caa57130c2648a7896e719f45b9472387721c8aa94c5550b81549e39a87249fb7165c2ac8fdaa9d316542dc902d1fe14e0641187851faa4d3498d80b1270144a6977868b0e1e44a2a05c2af29d11bc61d3936526aa208c4168fd50eaa502c37883e0aa4b0e9c33d87d3293d548e3568751104d4d5e9ab87dc8d970e841a58fe68d0b1a143658728aa431954764551f8b4a15242de551d8756070228ec6d70a3953cea7984aca07f518481f551b879a4d52982c213042217848fa41f983ee07e400485e122190c1602b8304a5d700b49824b1b874a2c6a8bcc11f22f14ade2cb92b6a45700d491552a787564baa07cc0f9254d19c634e8670aa3300b475347c3806a1f0a03dc22500f51f461e587d0909f0fdc427503b8b1a40eaa8bc3cb17ed44ee1d2913a8f03169c3c085bcaa2b14b4a7f53978aaa4e5aa89c555151954461d781c2aa1f0f041ce5413a826170aa58d4b103852c6e1d78b1aaa1b487c5a2516183ba458289dd13b0385542e9388820a33f467c172550989ea0ba2a83d0192515541638b886310064d92a81c5b1096554062bc8583095d15f62d8853a8aeb15d42be54ff80ea109aa7ec0130012033aa7dc64d0bf953ce9968426a9e31c5c7ea92cd878e4b32a77c5a7078e537e1d28e54a86b50d428454d7877a1ca29dbd3b710e14d4e9a985bea2f7169c93c503fa07e45ec96352dba4b64b6c10a54cb8b4e0f1c1d18e54a987169c1e38e54a97f1704727ce4f07c952ee2338e28a96b0f1c3cc54ab88022f5e2bc858309512c6e1d98bd689e34b9458d42b389be0aca15ac2b509e14e260dc9388a94f169c2df54a5880a17e42f786e50a85528e1d281c2a9230e9ca43548f8746521aa3dc3c72735518e8168714a6e30ebc9b846c7877a1b1c39453558b4e4d52a2ec5a10909506ea0d8a10a86b412c175541ba6f228729cec415001e17f28c3d37916390326064802485670acc8c353938c424802364c04108291aee602912b149113c636486ba81b30364752400b8016002408144e789e2139a7a1c3bb27393cae3c293789e530e241bf82ec9c3b0acc1764dc18dfe38b2084cdc1021238a40838dd88f3f029410f879e821304240858dbc9bd701ac6f4c03f013937067288e1d021a370216dc2db2725379e6f58f291bd2087c1158de69e5337ac11682231bcd37a66f482251e5137ae6f58f2b0436089c6f34f2b9e8608746fd4deb9e62) (ReplayFast.packedGroup 6 0x328c32285fd0c4a329437686f9194e55b464d43158d4a025601b8095124a0c542058d7b2af2327a205c61b2aea325c84a8125081635fa18ac925012a0c5401b801b196635946bd83f70c16186c65c91e31f5e334c6c0917d0fc61974314863b0c7a19046bf8d831a76199c35981d7105d32e601b801b2666353c1c783950c7a19046c18d211a7532ce4929576995b1c2c69a4925924a32b404a468380ce1a0a656c675092a344a492c0950d460c5233ac03719fd102e01f86970b0615e4a964315806e557caba83152966368a18ad4b3062a52cc67543159b2e1be46408db085af35bc3108d712ac5025601b8d772aea361c04a80371aee55d46c384010e1e160c1cd85790ae2076c312907b1f5e555204acd8d0dda1be46c7956d1b0900de66b867523fa19d467d8315012600dc1718da30c16006c6738d410816424404a8cba806f19d4673831501260b8c01b84170b0615e43548d43044a328416b84aa812b02541ad47f781260b8a05fc0a5017d1b7631d86a10dab0a4c2554675882e0c545eb440b882e160c86042e38e1e1c2ca7342d7807e019408c809c806f00dc67d404980ba44ca01bc31501260fe400d870f0e1a1c2c0ed8049006e0b8c30586dd0c360b5c2308ba71252249420485fd0fc618a431d863d0d4a19d46da86d5105d0b5e36e861b05c6182c0248037026e0c5400d8cad269e102c7d787e30fda3544843875f0fee326401f90f1203a33a416b8d8e8fef015c3fb4cad826e35e236ec049026e15c42bf930105c6182c0248037062a024c1fc801b0e1e1c3438581db195a361c2308ba71252249420486750bfa1f8c35286290f36369441790a50c8635046d486dd220132b617186a90c5a0b8c305831501260fe400d870f0e1a1c2c0ed91bb19721a8c233835b1b162e9c49489250fc619d42fe882f0c861b546c742e3862a024c387870b05c6539c6c442e3809204dc9a78049026e0c5404985710afe14243128faf05c6006c6568559173612f45cf4cad9f5e189420b870f0b061c342bc838f072a32b436986d7125a1b645c88327214a12a2656c6250e1e1c2c65682670d2532b66d191771e310b8e387870b0d4e1a2c6d98d591b5e1cdc37a90e7228a3c62024c3150126006c66b804908c62e6a024ccd7195a0c54049801b19b201246dd82dd0c4248241328cbc80930b8c65f804919aa09c46678cb299ab356437d8da2997f36c41388cbe8093012466f861b2376335266fc01b19b311845cd4cd7862a340a1adc03306b533568988cbc999f1bec65d4cad862a3354656809300362e6a656c46108c6336c1388cac862b0c542a28c81062a15143d0c5710afe140218ac3150f4235d466786fb1aa5333e6ba87a1062a121437d8d62995718b48f3484780ae00ac3fbc18f01211e866b485ff890a347a18ac8471f5e0c542428db8862b1e8468d88470cc6006c38684850bfe1fdc3168cd70dc61b94286852f062a32ac69c8ccf19ca45f4030917499af211c242864b1a96211c00d8663090a17fc3fb8cab908e3ebc2428063003644cc3f8903319bd1fde6b68cd922fa1f8c84387f70c963dc46a047f78e1a1b8c372850d062a42b46a045ff8cc6006c3868dbb05ba06ac90485ff0bc218841b586e3062a143499a87f71ada327c6d18d41005e42b43f8903304ca10242338cba8fef32ac6a582250fed211e3d0841700361c342bc857f1ad636747d78d9b108e335c6dd85e10dc642d43724847882e1c342bf8579108e46cc69e4d798ae215fc2844d758cc6342a690c3270442420a673c70f051a42ba3d0cd211af21e846734cdf9b7235d4ab58cde9b7701248f04d798dda35a66408d9a9a9b133439b4d218cc64cfc6ca47a19f5e1b4c3d0954499cf198c6734ceb890a36ca673c4851b5a1bb46dc4c8185c64d3a584c69b16f5006e331801a890b17440f840938b0615c424382710909006e6858093003633fc21d8c8683e31c2c39b41d3a12e326421d8d768037024c01f801b03e2074c3298d7a83a7006c6fa803f03e2074c2168d0a83a7194c6b6401b803601942bc80930b06074c25544899a42412a0e9d335003601942bc801901261c3c2c1870d03b6074c3298d7b0c3612242fe41d380360e3c032857900ce074c0348395190210dc2168d4d06620c946bc8b09070e0e546758d6919cd35e61c383951a7a34e46b4c1a92a112c261798223161135361c383951ad206b40d495091a9935a604985710afe550c0519320990332046854c838af2160c2594c818036019404985830af2186c99844898c7612ca00dc03f0126027c04e801b07fe179c2f781fd024a0e1c1ca8d692a9a320c87780af9af635b42148d86803700fc04e809f0732160c1c383951af202bc00d8489190237d200dc583073200fc04e8d79015e006c04f8093070e0e540ed8d69224606b46dd926923f607da6ddc03f0b060e6404e926d1af102be994811b015d35e601f809d072a15fc0ed80251b76552a244c03f013a024c2c185711ad246f482580cb0912198c3398d79260e35dc21b8d86a60f11242188d7a9af335e46ca8433260d552e04985830ae217cc092811f0912412c6b4cd692a9635e42148d84aa9710f42158d769ad335946b484311ad5024e1cc85830ae20e542bf81db0802024caad803f1bd601acabb85f3024a047c08c8489015e412c01295571b77))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac781842f1bba18f4764871100460064008801f1c5a00cc233860f223e41fc04d8e731d1e060c094840d104617042ff949b057a1892206c9870fd21032307c20f124a20240f8842d085e37740928ef8881b3f547f8860f0819119e2fa85e708be119c3458f0e8c7b0064008863c83e3083c4928809080200640088ee71dd6111c2218dd71dd207c4761863d835a149e092809a83e3083c20088091dd6110c7748cff07fe4be420181f109ce1bd477985270c7907c6200880903e23baa492c20f101220c620083ff10623b542198eda906310a421f8eea905f10041ff8ee508523bd2404c5ef0bce196a312c7110bce17e4368840307fe10142ce8509091604dc339862528ed1fdea8393788fcf195c04386af02261a5c06d8cb68fc7168c2df476f8cea51d2234c59508d24c6a3afc6091a02340c3148f008e8716b480146dd876a1ace158835d249519d605c92128a2719d428983ff0b92173c67d8cf9200519d61ff8ed68c7b17bc2fc86e28c5317342e390028c170f1c1f045ff915202044c6451188ca3b72287c3b30f0a3f54a11934c841f17fc30589d30a22226c28784b5097e083c4e5450f8c16274c2ff85950802143c2e085bf0b46169447c89cf249e059430dc5551195143e2ff83ff10461e147ea850e8a23182c4e985ff0b2a0ffc20285111046169c2df84b50c52186c28046298802453407888f88c4b406498d460b8bfe0ffc20285970c16186e9ef85028c170ffc20295308bff0ecc00883ff003e15142ff89cb0c16186c44d80d1017244ac3c2878d104621949b1931b13a618942e885cd0b8e32d465890028c4b0ffc71c8cc108c2189471e461b8c1615142ff89cb07664a7c42c88630f164de44a38fd328520a6c4b1460b8a8a17fc4e5860b0766273c2ac953f13a5182e2d489cf0ab2182a304c5d11a3a18922ffc6090bfe23e40dc86250c1517fe2ff85990c17169c4e946098c1612d430d86250c12274a312c5d10b8a172c68f90028c3712d42b9861b13a6174468e461b8b2a0ffc20285bd29d2208c35e8785297251da305c59507fe17fc2cc89d3270216f2304c3ff0b8253a441186bd0f0a3f54a3b934d263604dc0588673298d17fe20183ff25ce121c33980b10bd74fcc98d451387fe3b92107c40307fe10142ce8501274a121c35e86730162083a288cfd50f0a0ffc287cff1272251da186c30d2291132e2f085eb0d1d022e083808a811f0144085844d011d122602b802d2141102e0d0943288130ec433d858d0e2d0d6e91890b885eb182c1ad4195832a3c0c77b84331dd10b8e1718e890a263bca171c5110a1e3a5216fd1710a050b76094874283e31bec7784195832a3be421b8ee6832b11242188eea812b19aca76868a812719543298b9e806f166ca93401b85ba025400d8d85006e55246fa81951aa20b7c6c686f90dde024a0cac6f70dfe024e6c7863d1b0d006e01b8df500360b7c049819503e2198c6b186ff1b59024e0498195899a0652049c2dd012506568258036812707c46d0401b806e0b7400d86271b7615c42bf8504803700dc6fa8387072a0ba40a482dd2096024c17182f52a824cd416e801b081208b455281952ac1102601b95490c8655fa17ac70b1a9a358a049c0371bea0e1c1ca82e9029246f48cb933505ba5524314801b2aea18ec31e86410126324c6a78d591aa635746b08d3707f2199c87e81d70fe2357c30486b31061024e1ca838f0c7a190419382f5012610245c68aa516120cf414c8b9485eb15e42bf8539191e329c64b8c9b05ea143c62344098c8218f41108d3d0dee3522171cda71aae1bf46ca42dd8bfe122401b42d787661dbc98d41f78b6e1cda04ac037096a1222049c63b0c7a36d46cc86f71ab900de04a84b50cea00dc8ed8077193d01162aa86f0806f011433a9575006e025400d81f71ada3504017860b08c2015420487e70fda20243af8093011e08846ab870b099616dc6d683f30e79024e33a9575006e025425a8093021604346629091197507de02286a90129011633a9575080200dc04a84b50126006c387870d03b60b5c30d8d6f1b4600bc2318cbd008a0b8c6d786450bfa18946d8840b1a86089402a909104ca331c0fb810b011e1d6c819917d0df6336c16e8d588817186c33a82e31b5e0c5603b905285c7186c04a867505c6350c8ed8697096a2492171c61b012a0b5c6b78463197a19d4aba8da3006e00bc25a8093003608948519091198d0b5e33a9575006e025425a80930036160c5cd82e31b4608946a191db0c9a01dc829828b29e500de16b80372aea025425a80930e1e160c2bc82e31afa1a9436e8d7e85af00dc67f8095096a024c18a840b05ae0b8c650461b812a12d43fb42d7806e076c16b861b012a12d40498c810fc61be41718db08fc710043878583073615e42b881db1b2e366c31086ed20f6367230dc03f012a12d4049801b071e0e548a7882f0c3643c488e846319c6311467982fb1a35186e68782711961102e18a8095096a024c1718da2862b0c542058d0b19f600fc1c783950c36447441787e2993f414c492c28b2a0120be035914f013e43c40d683288fc7076c30d954729f51e860d6809e8c37344c04a846119e6025425a80930036186c1118b9a8c37076c386870f080219142fe862500d600fc3d0809f035a33da205c31508021c3c38681db193e) (ReplayFast.packedGroup 6 0xffc7c38f791f3610b406984011f0e0ffc7bc842d0bce008c00c8011003e0a748b081fb263a248a069c9cb128e004400f80d31c76226a349c8091062251c33e89ca8c1f169c96b411d800610045eb870b0c1204742338513096a251c4eb85a729790476307893f11fe15c4385840307fe047434985f50bce1a32349d4cd0915183e47f85f50e16179c349860f19d524fe2bc8003196d23fe00194aa848f0fa41f7829d048d18263098609000607c246ac5af07ae073a460c5130abe184a3f9c3c706ae44ea3f3c0ef26bd1e662008405118223542d981750a851d9664d92a6841f03bc107446188c6118471746d58bea179c66d868e8c1f183c4ab867d13cd18d620183ff2a6512ae76b94bb1df512660659042800712ac00185ef0bea1a8424c8ce70c6918f6a9185c08c6b041420183ff19be33944e044ab8bde17d4350849911fe1a5c67385450802100c43d80f3095616c42d685131206205410c9362894f163c3c0441b8db2268a001c5ef0bce196c0018499106101762fa85e70d1e4eb449f40038bea17bc31e84a70b621a8413a84010bf21b5408287991cb63bd402e86e31e4e18d420d87f30eca000a3ccc5f50bde18f42d686d50d420a7439f46d58c7a16b43cc85128c7b17bc2fa86a10932100420186d4893317bc47f85e70802006400883ff09321f9c2e885cb099a18f43859003070a196c81a8d1519fd18f62e585d10c7a34d480185ef0bce196c20083ff2a9e342a499c40307fe101427484e719a51f9e2f785f50d4224cc24c88ff096a1f9a67fd2f923891f9e0e885130a8a1704413876d0ea221ec47c81d10fce238a499c499096a1a5c26885130b1e33fc499873d19463482499c58f0e1634844998d358bde179c20083ff0cb64be2690d4b5136533fe2fa85ef053a1a8267dc3af237133a632a8e4299cf100420185b5020212aa672c68928b9337e2fa85e708060ffca668487091a336e2d0868c91ff17d42f786a103a2336a3cccc810bea17bc35081d10d2e163c2d387990b7e0dc4411887b271a23fa66dc46711f1336605c8e36990312f46404cc7874e4a7a2ddc58f0b7520c6418840107fe3b5c773842d1df125d609088de848f17d400f839d053e091a4a0c975123607944a04ca387fe328c7724971824225c24fac4bd2a5527b645792d912ad25fe795882292f702f471b48cb919625ec2aa85ba927f25fc9bc893e92b34a9c4ac49e1a452208a2ddc5bb205e4a9a4e9c35d07e92706090890c931b04ec0cb496d87b64fe24a9c4010b66059497194a4929f1c2c499c59f200524260e08785259922a63c287d7207917fe0a48cd48a27144c2fa85ef0bce100c2fc83ff121227041d2812113ea24cc2ff88a906960f943eb8785038206fc8958589016202dc4f0848b0d12253a499c909138204844fa83a50a2617d42f785e70046006400885f9003e24cc3eb89530f0a253c0e08cc70b26526a499c3e506aa24ca4a9c90913820e94289840307fe1f5c3ed87850ea207040df93790b1202c44f0848b090e19cc25a945113a5242648483f313d924264a9896d121226342fa85ef0bce1a8434d89330cba0d3c32a8f6692a7254c4f6c9091e7d254e484898d12660d3c2f3801103fa17bc32e865507e60a6479881e512a5242615e85ff1ff2242246cc5ef0bce0064008829d042a0a7c32e81fb1bcd144e4f688d9026e04ec4c68cd50a2532e61da8cb899af0ef41744cd587fe10143678cd38b3e1422667cec31ba610ec7644cbd8e7e00124f6c5f90bce17bc65e855b13a6196c4f686e30ca61b5c7894cc788060ffc34480cb204d33161da836325620e2414f9496998318dc1064cbf874e498a65ec46713a532ee1ff84050b3e140a65cc2b106ba0ba2659c2b106ba32961e783249947100477a8809085a3c5264fd379193740bc2e04c97897a272a640c4c9113d273e1e687809297513ca9b4925897e16fa417d4270a351fa610c85b88e871664266906a8c7b272c2fa85e7080610144eb868b0cf234346d985868c5319f4717461388ce184c0dc88f88c27184c2cd870b0e8518962d792168c27119c2e6460f8cf219ec4a545cd8242275a2e3c2e31d19149e2a8855711b1119e23385c7086e149c2f785e707fe196c76d45c787fe149c2008ed48a4f119c2158443080220247754513824227d2233c4011dd217bc2f3866107fe3c0c2168ed8881b00e430942c187fe1014160420f87b23f720f8c5ad2629065620083ff0329048620083ff041e04840cac1f1081a065498f8cfd08521d7a206c40119fe10b44048d0a832b1034201840508ce06542e385cd0b0d065620088090329119e20184050b92173c2c3440d83e2100477a882f08561d7c78641f18a2610041ff8cfb1dca3b5467c84310c523b62090c20f08020ffc492880902423b5476b8edb087610dc6ea8ed903e217044118fd51fe210340d686fb1d81103600c80110a4d07c609083ff08023b54107892510123b6c21d8dd51dae07c409285fe83e304841ff84011daa083c4048edb086e3b6421d8dd50e220af42068e6d027607c446c81ad1d8110360118011035205320f8c2bd0bce17e41ff82cb0da23b82090c20f124a202400c81f1085e10ac2168ef91e06377431e8ec9081a02c4090934d223e1e143c68e73104621942e08ff1059617fa206c20f03e210b449288091df2)) (q (ReplayFast.packedGroup 6 0x468419482108f3300b402980908d07006c3cc86831a4d1e6600d82290446348a3afc62f21d11d4e6ba85f90ea515fe38685710e1615fc36886230a051d4e68386ff19ed1a0e114821f1a6d186e653801b1916324c1c78395191e0c9c10d93028c27006c3098d271a620b2c666461399ba0b241668cd08c1301a489145ff80aa4c8a2fcccad1a3d17be2f7844d087e32522f7d5671931173608f8268815f553405745c38c9a5452289c03d0d05119e2f086e288370e3c1ca86d3064e420a201d3c90385100626d85590a010e462648e5487070e441c182e486131c2c39c40c983ca0952061c00301860322160ce871ba6061473541f183e22a8c1a58a9e83e30d441ab8b8481a700348754011836e0c240d840038022034c00188f90ab6119a008c6090a26034c008800311f2240c2a886cb0de223bc2ff890c832b15249aa41218a2a3ba2069c0031182004409083a50b1e07c40018401104220b47e98755032a034c08e917b207a0f5c0b183310da6477c4c841f18a8a119c0dc8011074a15242e6870b0b3e0b0465d90030d9e04dc2d989851152170a0cac1b90e16167ca6d405d8eaa00661d2911a80230064008841b11e9008e07792e08023008c0088512804700640ca89b28023006444a80030b1e169c26485bf10423f4c47a89531376487ca1689968007004428986130ebe0044289800303e1004600c80110806208c3c280230bde231c08e85c30fc601722f7c5b700324a9c2f793f912f1008e00c8011024225d42f789c480231514008855512e90046011801119760b04367814c8bcf1cfc9a244038b1e100600184010806179a2fac5550bdf0d5c08ec58f0239179e2de85c10b4612d425444b3874212ca20dc5b5083512ce1a483e08837000c200840301e212ca202c4c30fd249aa107c5b3041d07c625a81f0823b393c9b2405d80ba00641ab835112f1017600c88c7069622f200cc05d053e182428980190836227c2c58405023a01742d385bf10423f4c93582991111149e823905c8837006420281b9024222bc38585a129b5101600c887a823b18242898003080212d489f8c80803f163c4414019803218242c785128033182428988090032149c30d40198c12144c00f801900ba546c14c88ea803f182428980191012000c2008403037216d42598101129e25d42c789710aaa546a00cc5ef0bea20c42fc85e7003e1d4c3698809000610040118019080622cc46884b30b62106c0bc83cf1135007e404801f0db21e6200fc8090c12144c418801f0da60f4c0dc8401080a234446c841b023a16cc29c870b126523661ae905691a3182428984c92a5220844118fd30f0a2564465c5a724d51e6636986d70f3122e62d3936e90630a6402e480980ba0a6441885ef0032085440485e70cba238c45c83f3270922e647185ef0bce006410a865d002202740fa48098da64dd4404841a911b1324441c3cd2a7520c6418805d0532007e01180190022007c8b048319062220c2f785f926ea1b8a441c05d053220c42f785f50bf2179c3a980030802100ca8186e2906301742f785e70532197441889150caa3c4a418c5ef0bce017414c80030bea17e4418875310eb3af478f82791cb120c630485130bde179c32e84c926ea2024789865510610ffe2d389248577155497242478fd249ba08ec58f12ea155497281211359034e93789ac80bb182428980d3096a047402e83ff0576163c46f88230f0a4a9c123888d11060ebc0e087e3826e3352123c6090a26163c46f88230f0a4b4412385b511cd18d609b81c0848f1824289858f01a612d446f88230f0a4b4412380030802100c473810109650ffe0018401080622e443a858f25a220cc3c280db10461f8c25942bb8c12144c02e80d3096a0aea02ec6090a26034c25a811d11b2163c46f88230f0a0ffc45c92a7099e01721ffc6090a26163c06984b5023a236446f88230f0a167c1ff8405075e54440e080b1026e142466a85a711a218d4465871b1945234646c858f075e070409b8cbb0a8a4de402e876511a1237e06984b50c12529c28948d98b1e17d42f3868d0242255c46f88d90f0a208ca9448d9a6f254444f380b10c69226e1ae91de90ff081410e822b1ea104c6098839c906324b448d950b245920261b0816306551c9e7188eab049e3c5a15dc5a70575047608e86090a2617bc2f3865d299a1c9c404891110fe169c05b92d71b823892404c5ef0bce197400881fb0032027486f472786c20d8c1f985ef0bf21b9400885e703f63abc79386d912811b56810854924690aee2c7812125a627b2123c5a70b7e20844118fd30f0a4b64935893a823b034c25a86090a26100c1ff8125053a048c08e83f3048e236448889150b4e48f4339867d204e24a2123c11d07e600640118011003e0a748b080d3024a179c0fd84b50c12144c2f786d50cbe379a08ec0190046004400f829d22c2034c09285e703f612d408e86090a2617bc32e82471222245436a85a7247a0ee4339867d0e4e24a2123c0230bf2379c692836106c60aec12346d5922224dc48a867b0b4e48f2069c0d30daa20244a38cdf01621824289840307fe163c1d781210386275c3c4945d0f6619cc946829d12c5202640488308dab100c1ff84870daa1232349c5550b79034e304851301a6130c64b40d38d263bec2fa933b0bea179c34786930802) (ReplayFast.packedGroup 6 0x26244c789bb11db163c1d293e710c6219440187552a3e446c4c0897311da237e0ee81e107ae05d446f8324953f0f5ca3749ef874a0f845eb87d70d7a27ba32fca9f0cbd27b635e89ec953f0f6c64149ef8f0a2a7a4a4c0b7017225224ecc1df03c23444689839c935b157c864494d878a5492495c9590fad176e09285da91f3157c3a1465f929a17ec2f886e303ba078432f833106960cac19389ad06fe0f5c47681e103b64f5232fc3c70cbe23e44f7465f878e17ec2f886e3074a17a40ee800f03c2076c2ca89ab17ae23ac35e86c1026e260417582ed06fe24ac19791cb0cbd26ae1e388f8929b0e940f081db078e26ac1f287d50fae3f4c3c28fd524ae27bc16b8bd728ee4d3480486730d7a04dc058898105da4d2c1dd89d9017a25324d5c33f1356267c36b8fce99071ce490a4c81a05a547a5ebd47907c12e262a786db0e092e0e7078e9d030a39fa551c58d0b792a7ea3b89ed826e3f6a4f3c5a70e61278e11c869b26b9275e05b81be917f0f8492c8706917722ec4b98993069222fa4e5c23920092716272911293771b0447649559376255433c89488d4b1cc435285be938317c42f4865c937719ec33e89e293670f4c1dc90129207166448149ad83ba005c01081e102f252540be49978be217a40ee800f002e076c04e865f8cbe26467518dcf1d6e087475449878be217a40ee81db1d5e3afc10f865f1e2903ee7578ed3058e03ea4bcc7851faa261c92a8ea492eb19ec47249598f0a3f5444a495783ba078465240fb859203ea461c3ab290922ee45d83370666230a45dc8bb067a25da48bc73f2069236e2c6951e916f22ec36088da83d324f409d88b6813307a408281dd001e005c0ed801d122e243c4ac80cf1c42388c10e8dbd12ae02624acc991121d245e0f481df03c2265c4ba8cb1195e245c48e83cf073a0ee41da8978922f07a44ac89751c4a32bc6588997020a17c42f485fb03c20f6c15083d501c6245c1de932b1269268e3eb9490922f0d2c48b499792b207a40828991801e0074067898583ba076c7108e23043638924acc1e9020a25d46588caf12b20aaa4bcc917126a17a42fd86d10d8238ca4bac105001e00740674971878a3d8a4b1c8cd13b24dac4da4953a1fe09f20f4c1e9128d253e2f885fb0dc507a64a980b7020a003c00b894f12ae026445b8083190e32144ac81e9128525661e783ef2025255e08283610555254e082800f002e076c0ee809d289d253e08281dd001e005c0ed809d2a6d251e05b890e92831b3c8e6493f8db229aa49dc06d00ea453249bd53d147a19e452149338d121cda496c08114f524a60408a2e924b004c00480d082630f4c2d79469211e3fdc0dc870b07724a8439a83f5221e04c2491c2b106be0ba248dc593017244ea48ac4cf228d244626285c0921b03c48aa49098a9616f2481c5ad099a176247fc54b26c523e67f4925691eb163c9b247d3a11e000c7fb4685874e1f4c1f144dd8b421a1438581b90b6a413426e8459095e435c47a889f09d61ca247ac459095e435c44f93a489670f1c25948ef8ce64eb2475c3a51211239e282930d0a01238e39c85d88e670f1c1d0873291bf0cc41f248d18f0a3f54a3b90010e29231e1e39354918300b410e8055265e082a137c26104de0e7245ed325233922ce017844100aa4bd2001c0a70086000a457c2eb237a531a454c13b06924e840df4799830a1e6244fc66b0c8a1212045c0510052022a44dc78310b2225243dc595227621ec16b4895a69a4c6c43dc0b10ce64d2a41ec5ab22bd084e323828d061a084a001c0031fbd20c6001939c9013000c7a146c780061b1a3f1c00328211d4e001912e8dd3000c9d846838006457230dc003295d184e001924c8bfb000ca0045f98006432a2f7c003250903d600180f481c7000c071439780060e5a0b9c00302e5051e00181468b07000c93445798006418a242c0030bf90096001802480f7015403d85fe88371cdc0024329808201ac21393430829042e085909a83a7427c8f940af9a3e17e46ba87530652106c24286830036160c1c38579071e0e5405781d30a6e545429683270c8a12bc41e85ef09ee0b9427a86131706186c5c4844d0dbe363a0e9c0af071e0e5419286e903a613d43f18d8f087e35ca3f1c7e3087e554a3f1c4f52aa1074e057838f072a0c943748db6815f0e540e9864f015e13d4020838f21e20c946db870b0e6e439c373472b8b1a169c9aa85bd06e2518a20dc5f91aea0ca4341841b0af20e3c7ee8b0c883717e46ba83290d061d4c2a2870b17421f8c5cf858d0b4e16f44108fd319e633dc20d93550e560dc435187e88fc717e46ba83290d061f8c3a9838f19e6321c67b841b1a362c341ad8aa50df6063c68b84f919951fa62c695048fc701942fc8d7506521a0c3a98119223e006c1ca838705ca33bc67b8ccb058e2e1a194c7e90bf21d4c3f1838f072a202403491730652320c0d18e48901317e441888091a3e35d43a9887b0c262254ab78db6912b006c1ca838705ca06bc6718ad3190e0614665487b80360e541c382e50e1a1c2c24286d10c3a21ea444c4f905cd21ee68186a91a1d20c62fc8d750ea613e4ab948098fd2347c2fc8d750ea61f8c3278809090a074a404c38f072a01a419481a322864cd405747e98bf21d4c3f1828d0516320a3f1c395071e1934a8a8d668653))) (q (q (ReplayFast.packedGroup 6 0x4eea04cc0991e420fb4018873881af17dc2f890b2813317dc2f88290806317dc2f8829100622704420403190ee3c8407280d71bc2047c71881251dfa09fc08c8e57014a076c755803105f2251c04c87110782092c17b871b1e3a0a3c12687cb12921ad41618844851f00c414742f783b61c9c487427f8bee17a417b40d79e42076c755887701ca246404c837f0be2003c00e80d7116621dc48c81db1d563c84072821d0496251c1e0827e85ef117c232868f1e2d09fe13f83a50f950a3e3b1908084ff076c755802d1232087479082f9128e1edc43b80e507820dfc1bd837307c61f6c3a882f71cae09fc1478117127238c412789490d561e3c3cd918285ef076c7558f2110ee02642f8800f003a0bdc06bce3101ae048c77e82f90b42120c4ad42f781b601e479081db1d560be443b80b1024e12d417b42f98c1a184417c8f168497092c48742f783b63aac016821d1e42252417b86ae929307b40f78f1705860be638d8f1c85ef18bc02d878f0f2e1e6c3ae820b226a0be417b843b1e3e3a4c29b8eee916724144a4891d0be22074420448388be047c2418de11dbe0874459494990ee3c8407289051286076c75589190e4e047c6f0821d1239251e43b8f2101ca076c48c890507820dfc2f887d5106e25241f18943128e19cc33e8727136a048c2d0895b932643bc394494783b6251c7554949920a0e941d78942928f1aac10f891c923317dc2f881dd05223ae2482c90507da17c448285e9123219741dc870b03ba077c0f081db073a0fcc83a8d0892330ee443b870b0bee17c40ef81e112320e7414e86a112261a6c688491987da24161dc870b03be07844828d1d073924160ee81db120a3afc757821b07d23b4a372c5f70be21a842f481dd0bf6076c372865d12321b647a08f57043e3f0248cc95b0d363eea482c87711f70a742fb85f10d4223ea0f4c91312321a6c0f448fb93023c8243bc09911f622441d283c7120a0f8c3ea8fd310ee02641ec83d7110a26a44474905813223ec4a38905110a1a6c4ec83bf054d251e2fb85f10d4224160e8887691f702644d9887691e31a6c79048cd9a3a404a454c2750bee17c434d943683d31b947e240cfa0163af204cc09903a2033c45a88a8819f033c4784099819e07a447881e911d20f1445481e90132163c0ef81db27fa26247e688fb016223941df8c8a916b132445d41e9916a06e445480cf0e1623341e083c7202626d41df81e8919b13242c788bb191e257245dc58f29dd22d608280cf116a4d1415348b58132033c39f48a9819e026438589bd074a22a44b483c527fa0f8c4ee87d51fa624140dc9429268627a2454c09903a22412067c8a90e160a64082800f003a033c1dc83d1202617c42f481dd03b633b465789470cba4cda454c9b3013224144d98099020a17dc2f888a907821a844748c83096a321a454c9b3020a53741dc870b0bee17c40ee90130d4223a4418ccf1198609e468842cd87420e420f4c94325b2169c3c2882326e503461d5912a81330b344cd88b50e6a034400781df0042076c418814d01320efc1398689115226d204cc021001e053404c83691176389473580b703d122a61d2873503be076c4b188cd12fa22a44a483bf04e61c6c7ed48318e6a166c2fb85f10bd217ec4bb89630d9e20c42004977877a07840ed934b0e86410c38d84f705d90b364cd88b50e6a034438585f10bd2003c22f82cd077a02e44e384c11c52174432d8415192e26ba166c00f004205341668369117602e471242cd8e16077c0ed8099077e09cc38d80b9138e38847198e1f059a25da4e3c1df03c202e49fe8caf2a1d266e45a873501a2077c0ed899b246202641df82730d1223ec09c88f0933717c42fd86e5138e157c3a1899a938f157c2f885e90cb6271c05c8c94992f38ac71384431c59271e05c8e34933717c42f4865b0bf61b944cd89c70db2194c7894c959c561bcc7164c938b5248f245ac5ad0b36175c2af81db03ba04140078017013617c42f4865b1322247c45a8653010a37724d9c1b90e1626ca068c105001e007406780d10d12403c22c8743099a13d4a2e4c8f899254ea645c68904e5321e2c7953a9907005c00e810303ba23a443b89050992394475a82791df926261d283e30fae1e140e1858f120903962fb85f105220dfc0ef81db05360394139811f024626224ddc1a506d926262f885e90cba26244c9cf171dfa1aa478849898be217a432e81dd03b626444c0c69b122521060ee81db1d723aac10f8f1081cb0394420812513122382420c26d130217dc2f8829107da21024c7c1a1035a14f2420c5f1095a15ac00b8841084e490c39f4841824e003c00b809e81cb0f5c136867313020a6c2fb85f105220fb41e0898f132612d4268812513761a6c9a886ad0b4e21040728755211126ee4c48912932745542f88017024e12b4213800f002e059404f498f83ba257448e89930d36080c75c4981823203c44c049898be207740ed881d132126062f885e903ba076c32e899111c125ce1aa8fe6929f0ecc2c69535059a4e6a197c32f12ed23b61f98ebe912f0ecc1f187dd100616342d288df0722225a46fc54726c50cbe32f8989065e25cc00cc019116f49c43ea432f8cbe26244c788ed03ba07844c083d7137622dc0b1832f0da6253c46f87d51fa645ea4ddc65f131201144c749818cbe) (ReplayFast.packedGroup 6 0x13c78984f71e16000c6f1807b1de608040318639125e3a54171806522ca14a443a9335034e107c76887f905e655f203dc0031bc6346468d84b1009e3c4a001c001009e3c4c27b80031d5a478c7858ed109fe1bf47914003809e3c4c240804f1e26000c10e8061a2323af2001c00109ee3c2c21c8057082e00b40018e9505c6063420c400380063af4000804f1e2613dc78590611da201844b340038002013c78984f71e1610e403d802d0096346468d93190c723a540018eff23ca4c242378e351e3213b430681ed049e4bdc3c788c10912060c3cd82f1020a041c1be8e5904ea07247224003805a000427b80031e1501ee000804f1e2601de30c806f80961052001d3190c723a540858e5900da000a030c611005a4bac16482270f21013e00084ff1e46013c37c8f0a809f13dc000c06100023b4433186fb1e25013677f86a71e3d00063318f13000218b418a8ef2800301843318f131cee346468d807b1d7a013c6f1800100563ab4026862704c6210410b91bb03f63bcc03780731c6a096c21d8e591d2a084c08381850119000603d8ebd00c2013c6f1807720a63c7c3318f130456000471a91152ab901de3318f13045639dc030807700e63bcc74a843b0f321d6c82483ea809f01040d691d88003000416e8f22800301ec75e80610cc63c4c73b922b0f1e1ddc000813d08763bcc818911d10aa43e474a40019cee48ac3cb875d03aa01ec75e804f1bc61e640008f271d2a060c1f9913680f7198c7898e7703ae028c756821f03de013c6f1805500f6011c71a82dd1e4648ac3c787970eba1f2489a8eff1cb2462c4c4407b83ae028c75686631e26087c0f7804f1bc601841048e3505fe01543318f13043e39dc915878f0f2e1d743e48eff03fa01ea104c1d701463ab43318f13043e07bc0278de300aa018473b82dd1e4648ac3c787970f361d7410485ff04ea041479383f329ea3c643548eff0ba246b216ec4f500c1013e73b803500c2010427a9153035a450c04f85cd12423c8c72c8e95009e38d491580a505b907be0518ead00c2198c78981ef027b378c020813c83df198c789821f0402015421d844d1de63bfc24a841d0f1e1e6c0f78208883b264c03043eba4560bfe27a8f2283fb018468c8d1b26123c640fe8249049e38d4414847b024602a62f094d1015213bc17bd1e9084d07f63318f13043e39dc01a820100fa1e3c3cd8209092a07be24b8874827b06b404f933500d63bfc2198ef28147013431381fb1a3207f417b91311e3201843318f131e4e1aa477f85d107d501863318f131e160bfc768813d0cc63c4c0518ef305fe3b4418a8f0b00c2378c73b802b0c0e08ac20e8ebd00aa3f2c3e1875b0eb2053c824879b036207bc10582bd05e20da41f98f26883b198c78980611bc608ac0518ef305fe3b4473b8f0b0322113c81881b115490c56317862b1d7a0c5478f42ff8cc6257478940a39cee3c2c0308de30cc63c4c227805701463b441168745108d028e3318f131cee3c2c0308de3014604f6756804d23de247a051c33100ae18b420b8191089e00ac303822b01221d6c3ac8f272092421c1f981ef083a44b415e82e30f863af4189836680c33c2c0518ead12921e5477986631e261bfc768879f0fea1dec3f887731e4e0fcc73b80350082472c74a82e30a7e04a403081890a6a316c5ce813d043e0bfa3cfc6631e2618b4020912d23963a523cacf0b01463ab43318f13008201ac68c8d1b0df23c8c311809d082a0ca40828119023e1e543228e591c6a3af43cf8f1e929301043318f13086e11247798eff00d6049404e40a38cc63c4c78589490146247e37c8f228f2b4d0c42a408d811a3c7a085c435021514a668d8d19096245a2240d10b1de511d62d6904c800718e40328de3043a000c21a91fe814f04a43ca407ba3163bca001c07b1e2601946f1821d0a5200b402a86191a32346c514891f021a38d402380a709021054012847509be161c2d890591de6462c3ac878f0122000c78584f7132713d473b922b1e4514a630c843523a23bca03dc07b1c6a029c08b85290d523c6203dc0db00ca378c226810d0d4e01ea032c065023246ba37dc4f50df63c8a4c4c4971de5260678f897d892a3bfa4bbc4951e3d25a68d58ee292cf13fc79149638f2e1fac8d5495d8dfe3c2a4adc069007e085a4a4c6ff1da1000e0c8818d1cee000c74a4399a51210441cc494786c21b9a23bc47708de42724a0c00d001205f249cd2a7205e23fa48cc3c70b4e4a0246cc3a51ca514762d4851c91670f3489242ff87420bfa137c01b04dd21162ad89409083006c8e0483d8b4e49ea1c6c33728150a5614a838c8ec7165c94147278ab220f235ac3cf11b110062cb8400809310cc02442c387160b0a323c01b1a55184e00d8d2e8bdf006c6994483867246fa1bbd46927710c2e1e4830a84f70ddc13d43998372501217fc33305fd0e5e1eb9464871f16c4309438d8c8e4b6a16ac01b05a90be62f885ee85ef006c88842178036085a16dc01b05b50b0e1cc8396851f133c9a1919d037a06ec21180c3004a1044842427f88b2133c996424d87aa223a125c70b29d502660a782af081d00862f885fb01321b8c79380210dae259a010c5fb0be21b8c79381dd1d7e005c01083d907aa060474b82fb0dae267a04cc38f071a4d0c04c86970bee17c42f4868b0cba)) (q (ReplayFast.packedGroup 6 0x86c7a841d3869e43620e4cf6d1e8e087c7994187928602f44da415990fe081479782251e7504f62d380d6821716d488b40f99fa6232a06ec5710ae6404a06bc4c92979033e36c800081471b5c000401d803a21dc4cb89348123169c030c4c925a9007643b80610e720072031c6790b2200861e38684803b018c030801d10ee008432f9471120626d2010c0050992261c48e898703b63abc68f8d1d03ba3afc2f885e90bf60784454802120260974404826b1c6e0cbc78d81ed01f6253c3c7833107861e6c1f282070fb618bc319925080f717dc2f4868b1e3619e4493406380c20a9c00e937f0121018643b8061076e0ed41f883ef0bd217dc34681db1e3619ec07d893c80c3018403180af2025018e03180611aaa06e4470807b11d1018e43b85f70bd20a643468063037225d4686406390ee17a42fb82990d1a01840ee901300c60234047867b01230744472408f8c8e350c10d8d58811b0744470406390ee17a42fb82990d1a0fcc0318db30cf6243a030c5fb0be20f441e780d707da1b940f4401d803a018444883e907de0fcc43e88cd00c717c42f481dd1a9617bc10f865d1b59018600e833110ee0f1c45583a707be1f5c7ea929f113a197c03088a5070a0e1c9a188971141018645583a707be1f5c16b88ab0f0a077c0ed86730cf622049df8272803b21f443b88ab003a22441d381db055601841dd888b068e25e49e2406190ee007403082a91122018c39c85f10bd217ec0f081db0bde3ccc071833b0499018e43b801d00c20aa444885f10bd20d54031821f011a19747b6408d90ee0074154806111220d54031821f0be217a432e8fe31aae404a031c5f10bd207742fd81e11a6e3d1c7f180e280c307740ed8ced19e2086c67a401d90ee01841f883ed003a222c43e80630532221403dc5f70be207740ed86a10d3601948098d5b1a8a086c69640658c26357410d8d4680c722ac2fb85e90d1a220433d81e51a1a191c809401d87da0fc443b88ab0bee17a40ee800f03be005c00e80630d1a220433d8d0d0dd2191c6ac8d43043621f2031c3ed07e217dc2f8800f03be005c00e8299110a1a8434d80631ab635743744063910a21f40f081db05ca17dc2f8869b0d42018c101821b0442223c6f7851312ad018e0ee800f03be005c00e8d451a8e1ba2030c1dd00c20ed41fa80d7079e0f4444788850d363d54101887c80c321f444585f10bd2197432a834f1ed9015e2c6868480ab136c2ac853c809f13b42099316809b4f345af40498b421ca201cc6d724ae153c06e40338cae021c22a4007863e0c641ce400380b20294003400180023b8c3318f13000610b421f844708863bcc77f8de31e1600e40199579019d00e63318f1300023b8c00184471bc610fc77f842d1de600e4abc8eac80730124768800300023b8c3318f13087e3bfc2168ef30072110c78584471bc601340d181a91d2a39dc834878f0f36475c0198ebc809b0124768800300023b8c3318f13087e3bfc2168ef30072111c6f1806b08863c2c01981251d7a447c04d8e77001a41a43c7879b23ae3a54296849710b901263318f1300023b8c00184471bc610fc77f84431e1606b499a402faae21fc2001c0031bc6000477186631e2655c401740398cc63c4c3158976805f198c78986550f3a1d6c0018de300023b8c3318f130c0a00bc78583050df21bfc7798f231da23c9c18a83f3007247c40e98183031a39dc74a82e120620da475e82f1041500e602a80531d7a40c474a402f8eb6000477180031bc600bc79380390306024402a805300ae3af474a85c31de500e63ad86631e26346468d865100723bcc0248f1f0d4e3bfc2e885610e6e167c8f5404980023b8c0018de3005e198c78984a51cb2023c4be40398fe20004771800323ce378a001c6631e26000c75e91731e3e1a8c78c80391e161be479186ff1da24424793403980063af40248ead00d2448c73b803900c23b4201cc0031d7a45cc01c81ad22a64cd425640499bd2198c7899173024a013201cc0031d7a2154286864d26f601a40ee80011dc6198c789860522f2456c88e91db1cb20bc407c80331e1600e473b87e10fda1d2c024803f1d5a41a476890311d2a0164427404980d207748ec802502d60adc9614039807a24bc012812f0a7900ce8bc91db01f20a2413a911d05e219348ad8e5910aa143403481dd0cc63c4c304852d1cee3a54094805900663b446b38187056e05640128779007e41248348eac806745e471a80a500023b8c01983f71a32256c1348ead020a0754003400380063ab401c85f31e3100e60018ead007e198c78980011dc61aa477f9579024a3bcc04e803920660bd471a826529f900e603187f12265000e3318f1300723bcc0018f190d521a8c4c040038cc63c4c10f80391de601ac0248f230ce6000c78586ff1da23c9c38d83f317422e541f283a71fe9000e3318f13043e00e4779806b009e0124791879d0402448c73b80611da206b48a993351cb2016c001882b1e4d01863318f1300023b8c4b190688093000477186631e261be42a08f0b224639da01cc06300023b8c3318f1300923bfc09291330072087c3f887f920921e9403e837d04924652024c0011dc600e43318f13043e18148fb8a29023e046471a8e590f2643ec024404fa06600044b440039d7a3c7c43a91dc8003013c78980610002) (q (ReplayFast.packedGroup 6 0x204481587fb10da114c2a2855f0262275446e8469115a131c2284469a43250a44b744538b1216bc85884cd08a5107e1cb841313b623e4209839713b6104c20e89b9120204c44f880af11a60f4c2d794691fee06e42cc94e513060ed422c80f70e860ddc2ee802509ce0d7415894d2872f164c26e84690826164c25284dd0b2e16bc20f90b108de12d41cb89f089bb129424084890a9a053c84788f6894b104c20e89b113721534240448987fa0fec2d4880f083112061fe83f907f616a436b881888d3104c480441f8a8a164c209908f029e107c4e68ff90abe228c09884bb0a3e27c220fc5a9083d104e2ac8481083a122492e841d0902224c47985ab25c6265420981d112be158c4d884b907ee0fec05c846b28321ff2209c41d136212e423489c30b36175420e84d10826224a234c3f707fa0fec2c8846889131d0c4db4481a552120428885ab08de13741cb88ad0912129228fc3f707f61dba288c5ab08de1374240839713a9137625a90e6896320143c6937889130fdc1fc81830aae1222240c7431392194c25889c90aae1202258c3f707f212c2252c8dd26ea242a240c8fd26ea233a237c59b0e6a175a234c6790f9d114e2c485d7083a114c39a8593136d114e2ca859313c9107e1fe83f9083d1076240841d08a60f1c1d2846913b6147c97181d1133a46d44b244538a821d0c22985450abe1292229c3a506ae1d0c2a285410902194c1fb83f9078e11bc9b088bf0fb614443fd84dd08a648fc04288a28a8315643a14481883a272447b85af0a7a151423784808a7b166495c45359faa1e14a3b89ed1fe101562d580548a07116485d84db037a06ec28181690846493a281c147004a1044281453388220092144c4590b3206e42d6937702024da4144869f29fe14cc294c0af0b0d147e20e88fc8a33105420044698a9a11a2238d2df02ca136c2384489810a376c76c84891dd111461fb83f9010a1142178c6c10696164465f40dd85e20372288c46f0db2268226ec46f120112c676c8f0322163ba2252c46f11a51226020806b013512062ac89cc883b10741d28481097223dc44c83c7243248fc4b08999090b43941f14481883a120443c88f707ee0fe42688ed71dce442ca714481874a10742408899078e194c0e888870d364ebc1f1448189a20fdc1fc8ed71dce442c77c86530caa24821cbc3f707f60e5a237c3c708d11076260841c81bb1b9c06e446987fa0fe436b92570b52204a070c69702020382230c6550106078c11a441f85fe203428c441d87ee0fec9d985930ce910661fe83f90dae147a209c3f707fa0fec2c980b90f9a1ff4260846a87ff0ff41fc86df0a3d0fae2c886790d090e6633c931a872f19e4234438f8b66493a1bec3b521550d1e2aa94be865f3db470982211ea10c7e1588cd6862b0a4481780d0860b16441ff42ff87f60ff43d642f5899a21a2179c5650ac61b5c28b42e1876640ea16ec33f068a0ce456841999d823b242168ec2822701c482c401d8b361ca200bc0170039016632a808306b2494c3578199022608d411987090e0e199c34c80590c22177a164c3c7074e1bc42c683e10dee1bf4912917a82c7058c97081af01ce03ac0a342918b160ffa147c58d047616f2144c4cd21ad09a64968c2e84c71f7440187d51fa60f1c2d3858d0d4a015a12ec83710723f4c7ea944a849f16b4266913c849b19aca6c400f801e0e62113c00f051d087e00784dc843b003c44f4217801e1f4a061c00f0185084e00794c88417003c3634209801e1f8a103c00f0ea50816007868283f7003c1cb41ef801e186a0f0c00f071d077e00785fc83bb003c2fc40f5801e03d20edc00f262505ce0078172828f003c0a340e5801e160a071c00f0af1029e0078484804b003c0124035806a029a06ec6db0001023e2aa8e52811b3cb40468f4f043a3842046c22b043e37da03dc23928bd00c639285a10d1d00762308e26801f037400780e3006200749a2808d0545007606e800f126a00742fb85e91152244c14d868d26fa243a018c0dd001e00c403d89348063077406e8ebf1a3e3474007801d011e404c01888e101e20f6472d82791225023e06e800f0bee17a41df868f011e3c6a071c0dd001e23ec00e40dd81ba241407140dd8e720394007801d0bee17a414e829f07e20fb4487893512261a3406e867b076208e448a931b01624352072c00f003a03947fc88e081cb039439c4187874a521a072c00f01ca2474493890f024b0f1c80340e5824a00742fb85f103ba077c0f081db01ca0a6c12583bf122609cc08b86a11061049600e85f70bd2077c0f0868b0d1e039412581b911c1038e00781ef11c1023e493867d121d003e00e85f70bd207744c381fb023e08140078905053e0fc41f6868d01ba24544aa8d0d011e404a007c205003a07ec08c812503ba076c00785730af60e142c290750bc612bc10487290fca3422007c987003a07ec102811f0be217a42fd81e1040e0a8c104870b001e038c38f871d122a19740ee81db130a03641aa8186802f12ac2308510801f007408c81250bee17c4148873f095a15ac2f8800f002e027c921842684131ce44c34207803a077c0f080e504961ce2102c98707e600740fd800f002e1cfc39c859b0f420bba0fec36f1bcd07ee0ee81db138226420f7c01d03a24d6407282a283d307447fc82a283ab) (ReplayFast.packedGroup 6 0x3c26483468a23527c3eb878525b1035e00780d70835114e1f98ea488a301845f343f78aaa4b5a06bc00f07ee2da42d3829901ad0fde00782d796d2165416ac88d1665035e06b8b2281c33d1c9828f328157168480784590d12161c27d8668801f038450f85a7150a0fdc07082d7150e287c385800f14e60f1c2b185a30372230c1ab8a5d11d60ef409b93ad0d9e074422883d7056249949c48fdd05da0b5405542d781c2169c5428a1f05ae0fde504923108a10b5e2298a7f001e29cc1e383f70cf20b5a229c0e10b4e2a140078a73078e287c43d83f7141248c419f8a6887ef003c53983531459003e0708a1f001e04c4229400f943e17bc7fb80db150e0744527800f147e1fdc11c8a7f12b21ee4a2f400f943e17bc0e88a4f150e1734435800f141248c44d48a68801f287c2f780e103a2293c1e6869b150e1734435872d0766158c0078a7f253e218c3c5918f14ba0fdc288400f943e17bc0e88a4f079a0f4c34d8a870b9a21ac39683b7211e06e42cc84cd29ca1b6452e8a69056205b4057839d04be003a2f7c0e108a7169c54240e1943e03845428453026229cc1d285ef0a4f0f1c7e8926a826316bc1e983b90e6a04c4293846e8b1325644d14453950e03845428a1f03a2293c2e69102868f0d5c1a34397a70e20b2131c26320a907de1e28e5481c3287c070858914fd038607085b70e7e07dc2298a3f072e0eac9f08a5c88a7287c2da858f075e0e5c53983c7293e530c3ea84b51fa649ac3988a4f0d2e040488b439783ee163c50f83970b7a4634a168450872f20844118fd30f0a49bc0e08a69285a282495383970d9e29720fbc1f701c303842298a87268a29fc50f8589a6e617c441044538766114ca9f8a7e88a7287c2f788cb10d63f4c7ea8459263619cc2c440e188a629cc51f858f078e038453f937126f21e0c3c28fd3104649e437b85bc81c3114c53983c7147e17dc543870b075e163c50f81b90b42527ca6187d5096a3f4c2da845924d61cc42c380e1149d114e51f84530bee2a1c1dc8a1f0b1e17bc50f83cd04721a6ca9d8fe5096a036c10f445388a628fa2fbca1f081221642f8cfd324d617be0e88a4e8b9b0ecc3c28fd5253e225453f45898b1a1e0c410934d0b7e02c425a905a8ad31f54410885907c22a8c37e93e68a231b64534445394fe03544bd445194d2033e37380ce87fb16dc9fc43fb84c652421fcc97f26e50fde33c8a1f05620d741da87f7263628fc431878b28ee04dc172801b04b64e221cbc137027632e452e42ff87ee0e5c17f858f07fa0fec2d391a508a24dd41fc445185fe169c2c783fd07f64ba441191a52a3e15444e643f98aa223da1fbc3f705fe163c1fe83fb0b4e46942a888c887ef0bfc2d3858f07fa0fec2aa91a4872f0bfc2d3858f07fa0fec8d2839707ee15544624397872e23cc1fbc2ff0b4e163c1fe83fb25d246943eb886b07f10e5e1cb82ff0b4e163c1fe83fb25d246943eb886b07ee0fe61d283c722f61bdc1f043f785fe169c2c783fd07f64ba441185bf112613144d8439785fe169c2c783fd07f64ba441185bf096a0e5c3c6886b0b6a2434078935907821cc434b84af08ba081404b935b0162031ca51951112890e5e17f858f07fa0fec2d3856885ff0e5c17f89bf07ee235c1e3845313be16741fc89f30b2a1ccc4c58081114e0d5c3f982d7016219cc48a43f9872e0bfc4df83f711ae4d8422885630faa3f4c1cb83f924d607444b545038b6a03c4267911688a31c2c1cb845313be0fe40dc82ff137e0fdc46b83c71186262c9d6868912a2527c3ea934308a227aa229c39705fe0fdc46b89bf078e164c461898b08a64fe44f94453872e0bfc03189be87ff02f43f943f9872e241a1fbc39705fe0fe42d4890713d64bc41fb43f9872e0bfc4df893106aa0fe43ea83e487f30e5c48382ff137e060c1e38fd324f2495c36986d913d6269c28890f487ef32f445342ff85fe0e5c7fc890685ff0e5c45382ff0b26277c1ff88d70102262c09d83f7072e02044c5813b075616544f9870b0b26277c2c483f908b242ec4f584530a9e269c1798907101a07ec3c289d712a10fde1fb81bb19f23324208814c87ff0e5c17f859513e6164c4ef870b07fe27ac2ad948d0af6140a1ffc39707fe269ca16890687ff0e5c17f8563243e21b481583fe85ff0e5c2f889eb07f60ff42f787cd0f06173446b82ff101a0ffe483839707a616d40e78fed029e0ffc4d345f1872e0fec1fe85ef0f9a1e0c2e688d726ea241a2e6c397010217322f7c3970b52241c4f5937511ae02044c5918f02761e1c03f8351284a27422f4c6bd1245178e2ad85028bbf0f149fe45cda31e262a2e1c6ef0e29140e2ce85028b07108c2be457984723f92299c9e10b79147e35e8cb88a2f156ca22451182ea05ac45844dda686089c0de81bb19f203b429944a581e6089a075d02b104a1702073c0eb01ce0092244c58d19024082240c4812099107636b841c8903137c0ee44698e7a0012229c5a907961b7c0a883ff066e0abc3e3445187fa0fec2d487cc883f123c274441d86a21c12209c5ad08dd0e5e20e83fd07f20e5c20f85a90dae104c4d889b70a9a145c815886d11e649ac144895e8827104c1cb88fd083e104c22984511215114e2ca84810a9a23da228c7351205106632987008827107c2d48413211e053c24484190b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e4013800f16a6033c575859b037216bc266860d17a60ebc05b82d3184e04ec0df87890eda1842169c2d32759183622c870b0c13403c344906e8bff0d5c1a58ad4822b04542ff81d116c104560078115004e17e42ff83a518220f1438583e316c21f543eb85271fa61e142b189a9038219a46268137077e48c457c88c318664e2415893ad0d9e098417645ff801e04e408ac11516a511ae1368e36822b074408a42d38ce617fc62d411596a6301c01385f918c21a6c1e6800f098202e42c98cfb0d32309c1d580d10f061e243c38fd30eda20043a887bf022a033c575835102761824041926b0e5a159c306846b20520b4a34cc593017223bc9194403874a100a334cfcd17bd17e60078cbd001e132445d8027001e169c96a8bd30bf2179c63045f98b4e163c2df88230f0a20847e9800f25aa2f4c2fc80270e160c548958c2706e21cbc39f86d9272a30fa32fc58f299518e6977868e8c5b04cca4946058d0e1a0405345118b4e149a1a3c0cd01550bfe36c8c3e808b1b645c84027868e011447c800f004e0bfc5f380b70c0a31ea228c3c70a210d1e01382ff18fe003c2d3845086070c0c43642ff804e011417f8b6924620d1a234c3ab03850e0e81793b285ff0e0c14c802718fe003c2c782fe8707009c63f800f099222ec63442ff8992220c60c410f8bca459a06bc0670301009e06b800f004e0354348865f05fe38ba013c62d0532009c234810e83bf035432f8e36821f003c087863909822d82087c0270c5a0f4c022835b24621654007810f0cbe1a4417f8f190cea48cc334410f801e009c316804503be0edc08783f3256d043e31683d3004e01147fb80f701b616bca3492310372003c2cb855f028e42c40db80af096a124403c91af0b0e141c3a486bd073a3fc411b885910c21edc3b6945f021e02e460841df876e3fdc06d923107a60d8c957869903be08249ee81f30d7a0e0c7f888610ea21a7c139803b12951a7e33985970abe42c425a92528d332df43098ba28c730ecc599927316c118b60138045001e18b41e393fd29221f5c31c895916c118e691886e700022564334462d804e01145a980cfa462033c61f446991f2011206bc027008a157c3a1802781ae0f6c01340d781ae11a400740d787f6009e013862d18ce011400780d718ce18e400746838caa07aa31cc4c90b1a18e4613900910c6200ca5346398b1a0eec0a485a70b7e20844118fd31faa48747f885e9187d0b5e2c685bf205a4a2a013c639001e1a0c01382d68d1b19541a78708881708b46fc4027801e106c022800f0b1a1cdc013937f0be1009e1e981df004e00342da81cf1fba50b40c183b7019a0fd49578e370816411c4768de51e1a043478084970cc63bd478a822521311a0e0078c670b1a17e233ac6d92ab119a636c8c4c8cbf02e405b8bde860b51d43c28823060918e600786290e6e4a4a16bc2d716cd18a626493fe85ff19e433d8bde808b0bfc02281d116d1011617f8c19008a003c1e283a507c61f6c3a8863918e9011617f804518d11186057864c808b0bfc5b4804505fe2c040078ff701b6118460c460581aa1a4431445eb86ea44aa230c69b0c0a31d217fc461001e01142f582ff1592074454c42ffa8e20bfc57c4627819e2b822c4c33d1235118602285eb0b12118215cc70d057111862308627001d11860e885eb008a162423042ff9256415202cc2ff00b1000e17f80028c570bfc893461b81b6053c8b744618bd60f6c23082a68c0f0f1459944618b2a003c1ed862b28e2415497683c50fb630cc34283570f560eec339913b01622e8c23093388bd7003c2f58aeb0c0e0a649bf8ab88c0f17ac007804515d62b243038a991fee1a6c579861b098e20ec55c461b8c361d0a303cac9001e2be454c8ff701b6184a2f5c5eb0c0d19468a881788c9b139482645eb8bd618b60e8800f26fe0a6459145eb808a18b42f5800f12b220e4323cb3316b618e634d94568bd73fdc2cc84cd0e8618e405885eb0ce64a24023861b21a118e63a184590b5e06e42cc9043095702bc84e4017802e12aa316c00f0c5a0744313462d801e011431586271fee036ca38869b0c0a31b2315d4711821189ea388b608c3711642d781b90b3202bc2c3848109ca03348214605898e1812309c69b0cf2130472586ad06ea0dc47f0460796a60114007860728e20a246304607801e301c34d947118c225643b58607016218463048c5a8c1b1bb43574609810a514a303d47118c20ecc2ca934b0ce63f642638c5a8c0b021432994308bff02142638653022a4fb435845fd810619546ee45fb9dca174476c428f8e72240a022c00f051e011423445ef8b2a463a09ec3a70b1a530a06bc13d17a50116147800f0bde16340228aeb074e1324a614045851e035c00785ef03a2163402285f9911a301a047c5a7011d147e0678c52851f0a3c63f8aff001e165404089a5186d0a3e14781d101ad1156042865308a90a3e2f7800f0bf217bc2d3858d051e20844118fd30f0a3f5490e947720423fc457081370a3e2b522fcc4c905fe169c2c685bf104e20943b687ab0ea201fc3a78555110601645be45f78b4e16fc411878511064a9c5f945f18992220c5da45ef801e035c2e681d118311736264801e868f033c62a40d7801e035c234834701ae169c2c68b5315320e9c047c3c7011d0d1e06b8c691602) (ReplayFast.packedGroup 6 0x19f455e46c58cf219f459345398e16162c00f86c50a8a167c26d84bd0e8a0f349a985b10e121b4c29c81b9094651623a2c5550aa22b12384c8830e111b163a289f50b6e1354005858b110603543628e288e8b12f400f858b1ff2220c123c3b90b161b1c54782470eca2cac59483cf275a1b3c1ae82b105ce19cc694826e8e670d444c6472581b65162384c555151d1bd614f86c78b16169c44183f9162d1b1605c930e8d4f0f34547467f89862d62114c04b045100ce2638032843b43dc10e42d187560b421bec3cf06f9037628680dc852b002c14a46698b624f421cbc3a517ad07de1a28b88803f07dc2fa801f072e2a5a00fc01f03ee0e5c2fa8af1098a154450380f126be19a456f466589862bc2325c69b0c11191e07c87d48c1315543c041f7803e07dc1cbc4bd003d07de2618c58803f182400f81f716622a3c2c585a7072e16fa304c01f03ee2cb22b3d379147113e62c5888280af19e402b42d7a6ae0f8a153c2d7251619fc2b3920e83ef07dc30482a701e24d7c1e385f51582163c27c41f78c12163c2d381f68c13007c602858b0b4e16fc4108fd30c8e03c49af926f17ed178e05e8a388a7f4de455642478b4e091a27cc6d926a50c869378ab0843b431410e42a7854e002e32382990015096e9728a008353294c9628a4480a33d847d2400b8c12002c02886470b6e16c42ad81a90e6e1c2c2f184f907e6096a0d4c3b70dca0f3c0d4425b8cc616dc4fa84d50e1106a60b586e523b606a4a30853e8017002c3044211879e274a005c0510cca192c05085b70c8e1cdc33186e525c616c41f683f30e160edc86f826704b634fc362832106fa0844363800b0ada4754394466580a2191c32583f30cc602840fa464b944e27e4300c3cd094f1a6c2aa84a689f3289c51584a18b161a9a205c69b139d0c6e261888286331c3ca5b430b9c163a6c0c28e7c858f16c405785e280a3014430442118dca476c18d831904210146323829900a109060a381b683471c2c0d142118dca45048ef9053218a47d20d4c5b10a7e14ec185831b0c96160412041a38b3e42ea084c5e50cc901462db805109aa16c405781090bc60282084c5b10b6e014426a80af0bc616dc323805109aa117c33183f3015e092439b900f0346437c08484f9268613d46648cf519da33e4163840c83471a2422c8265204e4eb46fa41098b6e1354a048d0526850146028864707e60fb4084945b015e16dc39b84c90b62198c6808ec51df2376411684db0b3e128c2c38ee7094210ec5848efc821316c4331864726ea51a40e792e3014208440fa84c928123b1477c8ef70a5e1bd400040518c8e198c1f980af0a1a0144050840b0212068c0d48e8b1cde180438fd1732891180677c8ec51d6a1c243af41099df20424762440b8b62178c4fa41098dfe3bda028c66307e60edc12485b70212099413690df0992394477c8efb1bb23a9c30080512a3242043cb875d0fd61cdc2058183282d102ea048ef70b3e441439484f51dad026e26d92fd0436026a114d0a709fe1ca210dc06700d6493a0eac5b10bc5036606c81d5044650f20eacea904363ada0e4c1c903aa088c1148f2e865f0cbc2058dff044a3d1a0eac1d51e751c2677c8ec504463ad20bfc17f1b8a374c0c98dda8df717848cd46e98b1a162c57e46e5a0724abc92d8211258e5082363c1f521be476c00d825b000e150a362c01b076e096c8fc42d1855e04ec16846a7897a220a352c59f10891a8634b94f88d3f0d7c54f46998b6e1d049d446718b4e4eda334c58f0b4e16f402e882c8c8f469c304462986ce3b4a308c041214d18362cf845b08ba038c0a385048c1316dc0578d1d268627d494945f9837652822f8c36905ba4fd20fbc3a503ed0b762f882dd06ae0d2c56745f185ba2b6c1a88c1c8afb1bc451144e3918e546c524440b88160cba235c36d05d5114e1e383cd2a2d07760ee84e3094615f2185c5750af90b561d0915684970adc125416f8b660f647ee81cf02de03d2169c6d906150a560628299018a003c2db80cf004e4d14169846b2951033e01380c5001e1cd4067829517ca02dc16a8be5010230dc28f8361175219540f2834f1d923a949d18e2485ab003c06280270e6a0a540678be5016e0ebc57f8081186e04ec0df87830f6e147c5b383cf03a22f9416a8c16852b033c0628295001d0b5642b807a852b0a540e885a709924b5459142958b1e17c416a83d3099220cc9c592d4819f031414c8027018a1cd400780cf052a147ca168b66852b03141f980c5004e1cd400780cf15fe020461b83510276147c5b38c170d3639ac76684fd052a2ea419580830a26374a067c0cf0bf2163ca1682d4819f1cd41dc85f9019e132422940cf8c124f8406746098e164e2412f93ac8bef232c26485f68bf31b9c2c78001111a19d22fbc2192a51033e0678b6688a7163c2fb888315910b4e9e986290b1e02e44418c10822b0d3c0f28452819f2d842c582d4819b520494440c5819e003c08a85f9004e0b4c1e380c5019a0e941f187d50fb63f4c591876d1f9a158c398869726d2036c08884c716b50be638d8506819b02dc59140c5878e116426685ad0b361c2c807868926964a2406680c50c461b1427d81bb074a0f8c3ed87510c8e19c417c80a685a704542fc8289004e17e408a82a708b216b42cd870b0372133430440cf822a)) (q (ReplayFast.packedGroup 6 0x21943aa805d15b62b8c82a9219158101761cc88591fa60174576921913522b0a02ec39900ba21922b2c565152d159ea388a028acb2a4c0318a9c8a731acc8c7446d8d8e463a22bc5650ead0a9e0a88b4884f71324526426f8da609ea131c54b0b4e0f2c36f82470aca4d52047c2a704de098c0d4801f0b6e1cfc40b858f0b76023c817875e854f09bc0d4801f0bea3182137c01f035209bc1fb8c4d0b1e0aea137c46d08ae098c2c781a91ff20f4c0dc83b90e160a9c1ae82b127124eb4367866f05ce09bc82042a78b7620847e988cb10461e142a585a7054e1ab414c92d70a7113e62cf86cc88db007c0d4858f0b4e15542de88211fa6232c608829d0532003c96b8bde88af06a400f845716c206a42a585a70e8a15941238b4888af098c0d484570b1e16ec41088231fa61e14465846d16620a643ad42638b1e007c0d484f904c616ec4108fd3243e208c36e86f10ace0fec61e46f18bea31922b3cfd50f0a06e4465840907f61d7c6028bd10562452c1dd801b0acd1b7600f81a909f2098c2dd88211fa6487c4118fd50dba31447ff88cb17920a645fd46dd8352007c27c82630b76208c3c288211fa61dbc36e86f111960a6460a46dd835216ec4118fd510423f4c46584090b76208c36e85bb10461e142d3853926de0a645f8476f8b7620847e9876f11960a7460a476f8b76208c7ea88211fa60a7c4658409053a2eca131c02718f63fe4630826303a230423a5c69b252113e62c781a908ae16ec5b2882110463f4c7ea88cb1ffe2cc4590829909f1115e0d4801f16c1091e90f8151048d023e22b808f18651bd61da89d28de32f8c9688a828d8f04ec1a8916a8d6704ec8b545bb8b4a24221fcc4bd0b760fe2350c35d23451a4e041944c8b7719f4913456986da3a1a2b3cfd50f0a4e9a287c35114ad090e1218758835317d40d444578a961b5c463408f8742023a0d4c4570b16007c2b481a9018a152c2d385bd1042208c7e987850de2159a271c4891815115e00f8569035203142c585a70a9616dc2de88211fa6487c41187850dd6115c37881b90a96298c8c783d70dae295c7fe84e288af162c2d380c50a9616f4411878510423f4c3788a18848f1b7c93a402f805e32aa0d4c56908ae12f40ef81a9048e1a4c2c585a70a9616f44108fd3243e208c3c283b90e16152c2d385bb26f228d451b835d05624e2436793ad05ce19bc82044578ad206a40ef854b0b4e162c2de882308ae12fc3c2850f26f2290a22bc56903be162c2d3854b0b7a20847e9921f0352115c349c58b0b4e152c35085bc88af162c2de88230f0a1d2c64f84570dba290a0d4c4bd03be06a4359858b0532169c2a585b910423f4c90f88230f0a1b1c2dd8883148a0d74349831f838204dc367831e835312f40ef85a70a96162c2dc88211fa6487c0d482990b161b1c182888318011b1e4418a468353077c0d486b38b4e152c2c585c38d4216e20d4c3b70532169c2a5858b0b7220847e988231faa170c35981a88d4320847e988230f0a1bc22e1d42914a506a6a1481a883bf007c0ef42478b4e162c00f81df0a9616f44118827104a1e143b687ab0ea201fc3a78247283612fc35086c6848f007c0ef858b0a96170c25e88830532091a378d12b0d270dc492b45c38b1612f44418299142651c459b41df801e033c14a81de8ad3170c2b48ff90a9616942c585bd10423f4c90f923f119607445fb45c38b16007c2d385c31ff215a62d3858b0ad20fe425e8883163a0a6c5964569897a15a22e1c3f9097a220c5e9829b180d15a614e86f487ef1b9c05141118dae546a00fc69302220fdc574801f00322b7a00fc6930222007ca7b8a9685930e9c1e385a70de20b242b487d71fa63f542e1917a8ecb22dc88d469382221a4c3b2801f03a2163c0058a1d16420f1c7e6476587ee044400f81d116a11d7e8c78c248d27007c08883f70ebe03bc9af86928ebf0fdc08884f88d27163c2d38693105a1d542aa92e526c230f227cc5f516a10fde1fb81110b4e13e40058a0700c22ada1fbc01f03a2169c27c800b02222c841fb8a1c8eb72c841d781c10ea704dc3678cb88e8b0aec5a446ada31e296a236d18f1679044600f81d10221115e8c78a348223044422b8a930b1611b400589f7151a12fca65446d8222007c22b84bd15260f1c2d3858b0b7e20b43aa949f05362a3222bc1110b4e13e400589f7151a12fc96a41118ea6115c25f88270ea21db441187ff0e8a162c2db8111003e1d1400588270eda1eac3a8882500fe1d3c22b84bf04ea11b2350c275097e4de4236d51300b22c1222bc8270ea21d140058a11097a19f49298a0e822302ec33e846d02221ab422b86a08eb30f5485547458eb213e43a988230f0a461c1ab87448eb30a6c00f47538b4e4dca3a2c5550b4e162c2de88230f0a04748c3466586de3b4c325c1f1069a436227cc29d003d09661e68ff2803f169c12c801f001613e45d98a4d07ee2b1a31ec69b0f0114e68c78bbe803f096400f8ff9166213e62c7825909f2199444144f9879a192a153d18f17e1096625e85390e8a13e43a9875901760a9c566867d0b1616dc2aa952904b2208c31e80db0ffe1a5c236845727690a9e2c582a68eb31d4c27c87450a721fdc529475389f21d140058539146651c45dc474b946e3acc53647498aa2155454a4745803e3fe437a47098cf2) (ReplayFast.packedGroup 6 0xf6c22f802304fa164c1ff427d87b61cfc22f8023078e164c4618817178508be2c988c282bb1b5c911942881931b9c11780008047008c631801d16c60e949608c4f25e231e40ab833b1749008e00e80c902ba31ac1d9929f10b23f4c5aa827d202a30249fb802318ce487c6204145a47e4bc40a28c5702ae31fa17ed2f117c90b4e0768024819300740ae80c905362e646048b5504fa1a6c93582d325823102064cb9917aa19f439f856705fa03242b542fd8cfa1ec441c924918b909f62d492f118cd057600e851f053614fa072d359121a0e2c0ae8161040a039493341cd8f821edc7e9869b24d6080c9ae85a304fa0dec06d82fd029e073229fc53f06620d2c9e58355162618745c5453f878e18fc32e865b074a0f7c3ea8fd30c36055c4d4853e8c372ffca14861a8cdf1a6c335c2d3135119765bf938f172518fe31f92c10cb70f1c59a869b074a0f7c3ed8751201a12e45ae463f96264b8c1d28fe71751055e1e381568c3b0f5ca20451f8a3e0e9430e93cb00460d54589461d83a20f1c1ef87db0ea22c9433e924916b9186e9788c528a7f4bc460b44038b26100a28fc61b0a7e0e9429385a30b523fb4978851e8c3714fc67d8b248a7f14fc5db45eb8b2249820a2cc5706762eaa09fc13f028a00922ddc5952a4908fe11f92668ad7205c6144567817a2f5229fccfb024a3022291cff7093706e42cb90e7092202bc85d41f18b561c2c2cd848503e211ba242c59b0e6a17621f4c1f300490dd648680f1127615ac85b914c86e743c40934301867e26a4439875510de1eec43687c50db242341ba837328be186c180431d8e7248e2186c4c109350b4e43787bb10da1f1416941398766234204ac7d5291d007600e80950272282c0408ad715f62a6c1e985b51fba036c1f340bb817619f424287ae8273007404a8afb02720a7c55d42d987561f4209cccfb053a2b2a04ac01d012a32f45054095803a2bb404a923f03a22b8c9c78aca812b007454d405d85620bb200ec05d003a025495086810e6a00dc1dc870b02722a5c0dc83d3211e04c41fa81750e420b641b54139a53a025439a859b0272438a0f8c4910a4504e639a8037254209b412f8267266a198c09c8cd913f104e61dc870b21ba264486f830d07d241dc1b54095a54200dc30e868f0cd61cd409c809511e22b1a04ac1390e6a4a8401b861d0d1e19ac339929d01aa0254723869b0a7e1e243a89249158904e639a92a1099600dc30e829d01aa04e45038ab7016e19746748aa682731cd414e80d5012a38da00ec01d03e204e418e8ab2893748f4242c56324650c765618cfb15d104e60f88139158e0f1455b83a3291e1f543db8fd304721a6c9ae925700f62b7c57c93d7152d04e60f88125155a0f141d283e30faa3f4c92b89a9157204e49718ab083e307c45748ab30cfa4de43c4875124922b9a0f8c1f1074a2adc1e383e30faa1f5c7e9878524ae2be418e8a0725a2158c93c8a970db253dc56f431d83e2486454b41f183e20f1ca0680950fae1e142c994a283e3486409cc1251519007602e801d02722ba200ec1f100ba121400e8aa7158e07641aa83a50faa3f9c7e989a9152e2be49718ade83e30a6c0f88aa70caa281c553866315e202840438ddc83e3017409cc485003b04e40f884b909360c7432983cd0d361abc41b8fd328521cb4062801d1df2405c77e401d8da6159c00e863f0e4d159e3698f11092a1c9a24dc6630ca6134477c4139877e1c2c11e829b0cc6028424d81390ca63be46ee8d090ba2159478181d1088a3b6c82590df151507c657381f1158a2a541e283a507c61f5491f8fd313522b7200ec3bf0cb643bc343801c82732b9c09c8a048acb0dbc3ac836c893712e42608a04849708f41ea824a890b01742cd83bf206a49141338eaf0cc6028478a8de50456194c55241f1890a2b120e9c1d303e1121650285df15cd0c7656183c715864ff44fe4065879a1d2a02ec05d00ca1cda02ec06515f62c0c33c94c100ca0014505829f00b9019602e848500ca0c7455b867b09364eac503449b853a2b1c4598aa6863b017424280650d22126c33c831c89371fdc7fc8a8c863b03547178095817202f44fd4065876e159454b81b907a63fdc84780db012a126c563869b07e62a9c2b392e315f216a436b8fe5000208dc81f84fd063a01941ce4567954e2b1c56f92af285d126e0e88a96812b159454b8299158e3fdc34d80951e42126c78086a9202e3c522b2c485053e0a642b2947113ee0ecc1cc908f202a21642d48fd3001e26a40ba8a00812b3c6c04a8f208acb51c44fe448595fa12143488abd0e12159450680bb2915159614e8cfb1599121657e829f141a2a747fb80db0172074456693470ed21dac3db87850bd6517a1f3c0b9268e0f9c068406386da4f6a02ec05d00c62bf45778b03078e0e949fe8a0d153a48649718acd090a2c02031c56500c6159c5744063878e0e9c0318afb0b2a5244a3d87d50fae1af47e98785038204dc54b85bb158e53dc92b8af88b7750a47ed8af88acb15945768ae9073221647e98a9324324b8c561942915d515961d3806315f62a5c90c92e3158e2be4242c5a90a4d017602e8afb15fa2ba456f94910faa1f5c7e9921f0a6a2be202ec05d090a2bbc09c8a0c890b018c2b3405d8aca01745778b0315ca0f1c1d29219090a2b3202ec5650732))) (q (q (ReplayFast.packedGroup 6 0x4fe41a6c58f0bea0b24566434787ae0ac41af943e86531684344842284830e942c784030d0a119472a4161a5e203c42da890d02c2133c86b90b7222d064e2c785a70f0250e44f38193282508ae178822b078e0ca4a4f824117590ca6178822b148a0f6c3ea87dd1fa6200c41e917b24de03143698beb02ea417c2a2891117dd08ae11588b505e20c4e1fd8a5284b309649b142f1874a1442167c70b068d09061ed800b018a16942c782410b7a09664108fd3107909061ed82318a920312115c3db07f90736401951e828b16dc11d85611e1903862c783a5072101ee2c788d880cb156c12040238d821c14424884b10163f5486140218042025439b8f3e804301ec0788023004201ec0328b9901960a6c0dc80950e7a133c2da90d702e2159c8e7911723b6191488585711bea4314194815880f7008c5aa4065804630a45ea8b99012a0b3c6354023804601ec14d8bf5012a30e40108595078a0194342407b80f607440118bc317ea0f1404a85bb187101ee5a080238696025401183a101c201ec14d8c1b211a1f547e98145160649ac2b192ec80f703840e883a1012a008c60d908d0faa1edc7e987d717d2038403d82592852036ca1d40e1812a008c5b54069899e499c169812680cb19cc9514023878e0e841f187d71faa1e1401084cf08b24c6c9a6867327c5008603280211ff22c4a010c095004630e461a8c290b2214fc0104023812a008c0328069053631f45b88bab17322e9411883a90a7101a604a8023045601960328069053e3fe45924069812a008c1188069187230d461483a70b2214fca784069804608c4032809500d20a6c63e8be917c22f541d6853880d3008c1188183012a1cf4151806903c6099c0e68df305e248fc1b280e1062650aa0e6c0230462025439e834d1edd01a60118231012a01a46f983a10c161f54178923f078e0c4c60981cd189d0c4e1e383a10c161f5404a83131836073462b42f19be62dac1e382f116c501a60118231012a1cf41a68f6f069a008c0c180950df601a2189c59125d9019604a82490d2231f4189829d0bd617e461c8c3517ea0ec4032928a8bf302541248c7d0d22079439b8f3c8bd746dc9028f3f240e0fcc1104313812a092463e869100461cf40c182311ede0d941898f3d03ca30e461a8c2921c214e62c894f08627482490391b71d0a3ee470c8185044a3a841898f52828b02540a2422d87024612111c00d00120602110c5eb0442088c1168df684433d3c1108e10845714e411545f19e0a377c0c88e748bd73d946fe82251e8915ae7388e67031a371229fc679187114e65d5867917490d267068fa3044a3d2a118c34904622e62270c07502f1120e592853f16810d36011818306dd0d261a68353185108ae5d58b9917162e945bf83c5074e0d242f540698ce61d04241883f103a3ccc7b681c9045608540348dfe89072eac5cc8b8b12e22dfa1ecd1db1bcd025604a82b7012a0a7c39f881707b20a7c04a43d9812a0a6c1ec8483030617c2241c483247e2d52241c3d9030620fc1e384e10906304a270c3e50faa3f4c93594290ac64bb4a4e8b40890708bc5fa43d9812a0a7c04a85e700450ade065868907b1081604b820484a70ef41294141856e05048e1423186922e2a0cbc13b032e08c429c43d98b4224520f7c0f30b6207ba17ec2b109f1058e241872e82af0ebc9564095812a055c0b18ff917a9058e0b18ff902ad058e9fc815705fa0f649ba80c925c20d8408c816285fb055c7fc82fc88af0d641bdc65500710bf604a8c2906de0bf45cc423188ae1dfa0abcb250462055c04a8b55053a2cd434d8b1327f60dea243c6550cc63b22118c157012a2d54118829d166908c65a08b130caa07941a782fd06c22d2c101823128321e9a1ecc09518522e640f280951732195439f8eaf240e3c5217ec1e5069e19548d84157964a055c14e82fd166a0f640ab426f9fa61edc3e5826f0e590f6634d8b1304fa0dee3358b4a85fb055c54d8b4106a22d045898f3f07e60dea13ec2b106ba13e20abd3f9012a121c576409584fa1c2c1d2809517c20bf42b58bcd09c206e40ab8abb1f921f547e9867682af0f6496e8be5280e055a2b5c2fd04fa02545f080ef09c3025459242fd84fa02545f085a1074a0f6c2708bcd164a0bf42b58bc285fb2edc199860b02ae1f547e9926b0ac60bf49768aba89c3025413e8be10b42147c59241ef88b209fc2c384e103dd0ffe1ec84a507fd15ae211817181e216d426781708acf03c426785b5122a05c688b821d21ad03be077935f0b6a4ddc22c84cf095e05c485b90d68a3f0f5c07885b50396116426784af02e205b486b80c3043a24521bdc13b03ca0dec7354095812a25b428f453f83ca2c4a28fc18307b6121e39f866488470ef448b433b88b2108a04ac3db004602540e8833a87ff16d4243433b878e527c3ea8fd30e16495c2528b66812b0f6c01185a1074a1c2c19d83ff012a4bc41e3949f0faa14fc1e3851e8a7f305c4f18c52812b2b2c57189e301290ffe1d292c107fd0cee59a83c708b2149ca4f85a30b521f545b387b70bf201ec06d833a87ff0ffc54d85a92829121e0dc845901e2072c26785870c5a41b2211c5f9067503a607480ed004a030c2088486867716c4267827f21ae0874211833a8a3f5384a4f43ff8a4e2b2a1bdd2091d490cee061914684fb) (ReplayFast.packedGroup 6 0x198c03985a50b1e16f44118fd50b710aae0a293fb07aa16dc15583b52885090e0de824280e7437c0fa80730302443400691d2872313d42dd4145828a0af41a3829b04fb0af41a381450b6e09f414c86eb22961cfc68e427d828a0fdc14a41df9532151c54a414583be051404786e9072209f4a8f88231faa2a5c54e928b151909f600f83b083bf077c1fe41cd839a1f720efc14504fa0af41a3829d07ee077a27cc3f70c4d13761d794892a21051615e834709f2051468f84a509b913e62db873f057a0d1c14e84dc808b0fdc02244dd89ba205c15e8347275213e41ea86f5055513e61fb802689bb16dc39b84dd07e613e41c982b105e20fdc06745b98b722c122e1c18b1541064e1e381928b7746f427b82ea87ef14341fb44dda7f21cea1ffc0ef07fd0e4615e81d1068d03a62ce845901d108461da8210868f015c08881a881db0d14061ce9707e63a1a02bc0ab0352015c1c8834680af015c06183630b6e03b40d484dd0b1e27d444144dd858e030e2dd801f0b6e133c9d482f10e6e06ec1cd833b018613722ddc00b054910263a6840881db1a942ad81491fde1cdc04b8cc48187101c07680c3210916e62048b148a3f170425fc551163d129e0a4855b21510ec60478a9886e31a6c2bc433b8b621c2c2d0833a80af02ac0d4805716a60e941b883918aa22d6a1b8c3c507c61f7440185c109862d6a02bc0ab03520ff41a683c506e20e442a88b5f00ae2d621c8c2f1073607543a44371878a1a641d283e30fba200c2e084bd0cfd0d361a38551169d0d1e2c7840a8457154484541a9835208aa13dc4bd04f506a60d48371068e02ac1c8834d0b1a102443187f710062cc4a8f82c716650e465098363076a16349bf8b17052a1524a8f8823104a1d3c92582b1160e0e44595437181560d1c2c682c916590d1e0d4834706e20d8c1da85b70e6e480c7698c0106862e021b8c6a527f60eb21a3c0ab07fa2cda18fc655046906a60d4822b81562ca20d4c0ab03522a3c115808f0aaa0c7c59b8347069b0a7c58b43479ffe218c40185c109862cba18fc58f0aaa169c97285bd1656208c3c293e10d9e2c5c65c83af0c6908ae115808f151d08ae5478a130aaa13242e088230f0a4b642538b1683530ff41a685b707fa1d043418b788217162c0ca40ab8456042c05581a9063e3fe41a38bf70b1e169c93792f110e2301c40185490b7212f40b08c048353042c11580ab03520dc45f643918db616ea0d4c1a906e34dd40e1d42d075906a62d38a490352301425f858b06e2002c0e180c486e3169c52481a9180a12fc96a8bb0835306a41e992b10b6e1cdc9f082a4835329242c783fd181605249bf8bb107760a5436b8549032a1cac2f48452815708ac08581a901550c7e7fc8bec83530c7c7fc81a8863f3fe4561858f0b3a0aec28f8bf68157042c0558a4509922afc2aa9529104e20943b687ab0ea201fc3a7805916e902ae304810b0156007c0478ac7159227f42c584bd0b4a070e2a485c281570ed40dc831f13fa169c264858f25aa16fc556882110460a547e98785032a49bc1b88ac10382070c2da82b106ba04dc058924b23462b3400d80aa863f0ed41b28391063e0a54305858f11fe0ec441182b106ba492c9f08a528c170e4430584a7904a1d3c03f88270ea21eac3b68823052a0ed49f084a705620d749258b8109920162253c4c904c601645bb431f863e0d941da8a33001e163c47f83af0762208c158835d0f0a492c0e0875314a50c7e1b283b50c1620844118fd30f0a163c96c84a7176a0ac41ae925724960dc418f8bb88c1713242e04609821608ac30441a9958606a460246099492132456185552a52209c412876d0f561d4403f874f00b22de2253c2bb175d0ec615d8a468217129c7fc810a82e31554557410b894e042c11588cb0b4e21c440181710b1e0ec461284bd25e216e4613854718450ec6253816102e3042c11583cd0b4e129c568808f076230ac2c681708763042c1158ad1011e232c4388803094e23fc1d88c26894f0a9414a84a7001650b41fb45eb8b1e17aa253c4a70bef044414a44a782160f342fb84a713fd17de2d385f700c22aba2fcc67b0fd117ae2648832890306e424045bb8686497a2c8c14b23450a8626194bc821708ac08582a11ff20d1c97885718dce000417fc6d705fd0a8608582a107a64ac49ba8111019d0a861e682a10acf0a542c781958dae065229ccfd50f0a0ecc9a694770e2e02c409b8673115d042e29c810b1ff20ff2085c5390456042c04785a71ff22bbc57483b32029042e29c822b0ae20f342d3858f1ff22bbc267810b07661a5c398886b1faa1c5c33992a308122aca0b8c59d099e05c4085856725461a5c0588b1b296115c629c83cd0b1e133c08586970c1114e629c808f0b1e223444184bd140d158639293468a730d9429c437799720dda29cc3cd0b1e18f42e6918c86cb06e4178c0af268504462a4858f022108ae115853905e20d942c792f1258205845f98beb17e214fe36f84bd0ce114e61788365157e023c1e3822b074a064c232c6970a05042e078810a871715240884205a6b20e2c486935b24ce0812211c5a70d3619f443343b18b421c2c2d980f106750d9611582f106ca0ec41a392f107590ec600f808f07220964564436582c20d921d6c6e70cea00021c8c5550a922b221b2c3db0b6e)) (q (ReplayFast.packedGroup 6 0x163c02681cd03fe4d141e241cd81f216dc39f804d06360af491f8c1f0c5103e6026829b01f1056e2cf85050452140207cc0f9053e013207cc0f90b1e15440ad85510b1e169c2de882d0eaa208c7ea82ad2012101460540f9809a16dc39f93450b1e15440e680f882b7102c0d440f98b4e16f4416875510423f4c0ad82ad01f107362a885a70b1e013418d85bd25ca20b43aa82ad039a48fc25b888317ed0f165a782c916bd0b4e06082d282731b7c09c413f86be04fa1d8c16107fd091e2d4824686e316d424043478b660d1a125c1bb049508fe0d48bf480af0af402b40c1818208fa047c183011d07760dc81dc868f156c23841cd809a0c6c91f80f122aa4bc461e814f18c20abc0e68b9686370a6c05542a18b4a1b52026c2a1009a0d1c00c802b16322c8418a8a10809b0a8400c8b1f0aa2169c02682a10b1e006418d434780320d1c1508b1e868f0d1c057801905420754591434791be20943a788230f0a151c2c78019054200ac58c951d0dae194c20c82cb0e0d0c6e202829d162d0b6677c8d0906e10afe0308a128543006418d82d9057e0a8426186570812024451142d98122286a15fc31b009a006401583b90b3e198c94783470ca60afc2a882d90c1e283a15fc551057d0d1e59d834716190c6e00c85b70cc60c6c39b938505410c6e0158019009a198c1d883b90b3e4a3c14e8347161a2c1c2c7831a87632cec2c784c311060a740d442a18b4e2c541508b0c86e30bc426a434d8cc60d1e32a82d983ca4afc79d42d7911a2cba162ca610542296215fc60f142907fe5ac84a1165d057e2ad9010809b057c00c804d163903a626780e8809b013406d85eb02be00642d380db143203cc1b88b2c82bf00640af81ff116a28420ffc15f0b1e00641e38fcd03fd057e16283a5009a0064079815f16422c5c25e83c507c61f74401851e82bf006402682c501e6523c3eb878526f20b6415f414182be0502162c3a5009a006407982c50a222c5a162c0f30b1e00641e3949f0faa1f747e98803015e07542d385bd0a92232c59940f9919606a2026c01905ae2c7400c804d05ae03e42c782c5143220143c692d081f30b5c07c801916390c0e0ca800e81f30b5c00c804d14324dfc0308b570b4a1c2c07c42d785ae006422883a50b1e530c2628b1e85af013400c8a1103ff197c2618a1a81f30754062407382d2160a026c04d00322c742c7807301f22d4425882c481f303e41a68b2c81f3169c07c84c3169d03e6a5e8b570e1612945a98547169d01ce00c804d01f201ca0adc40b165903e600c8b1d00562ce42ce858f0b4e16f441187852a2202c42679073169e07fc2618ea703ca2c2a026c04d05ae006425f8303003200ac2c78347076203e458b815b164d03e62c783c7293e54943ea80f9166d0ec658c81a9129a2d0a1a3c0190676152459186071666191ca4f42d7809a0b5c1818019097d0c0e092801905b315445ac42d7809a006416c83c705ad0b6600c82d907f62c9a16cc70b0a92129459142d7874a163ca9282d70e1607542d38e55098615245ad42d7a996130c5af42bf8056006415f83a105b22c8458b84bd078a0b5a16cc019291e04943ee88030cfe1702162cb1d16a202f41fc42bf9632049459e4073963a01cc5a8425994b24b645de40eb81d6146a118c3670365083626d855b0c1a068a00cc01901650576a168a6280330584978801902ba074491f8c4d17962ff41e6842282bb00640b0820d03a248fc055858f046215247fc83ab08a62f1c5fb9257017a08e443587470f0a071416282bf02b908c67fc8c3c841b074436580aa80334bc406e85a7003207440558ff917a60834603422ba5c60312106c23905b1073619a840e82730c0c90f402b857a0d1c0a28139094e08c42c7802b03a20b245b481cd162904e6118802b074a07443b2858f05922d32015c1d100560a7458e83af041a2d5c3fb8b5102722d4c2a485f8827316745ab858f028a156c26d85a7027208ac5a7420d8b6e08320e6c1cd03b108c62db802b041b0a749fc4073897a327a026c5a7021900ae0a2802b009a052440b93ad0d9e4e4c8c982ea809b083402681d10aa2286a026c259028a0524106854500e60744118836327861af42a8804c846305142db823116ae1bac3fb81d516a1096610681d1097d08361068073005607440a281490b1e288c5088a190fee0ed41b18a1d298a0e541d8882326c609621d8cfd524fa14e212cc1d5004d083630781d10b1e00ac0a2814900e608341da8363298a0ac4278420d8c1e2c72039c0730b1e07441648a2280e708341ed85b703a21bac0a2823103aa01ca106c20d03a215f2106c259004e0f6c0158145021a168c106855b09b6086c2ce82aba5fa0272106c1d10b6e01ce06a80730e7638da086c3c700f501ce05c80b7164100ae0a2802b0d4a08340a2807306c607442a88b4f028a0744039833106c6163c01585b70dd60e941f287d70f0a075439d80d52836379471b810d29850836015814500e60d8c2db8516805701cc0159193102d00ae15e814500e60d8c062835f04ea16dc39d86e71bca00042a481831e1a26ec0d58e971cf204a4029851500563bd488e8ebf05f618dc3ba820c827f0ac40b38243027d01ce0a28fef03a2051415580730d4a05249d686cf035e0bac11192a480e70aac2a281d1028a05242ad81af004e) (q (ReplayFast.packedGroup 6 0x1d4403f874f00b22db2080c1c30099023e02683b90b4e015c2c7800b003209f404782bb0aaa295414c8a15020253dc088405781320136005804d00ae03ac086809103520a540e6854b15b1015e02b804d801601342d380eb25ae04340d481cd023906a645a8bba821b023c45a8ad081d7002c13e85f514ad0136005801f26c620847e9921f01d60434026811d916a30aa026c01f0b4a013400c81cd278e002c0ff8b38821b002c00f85a5021a295a088c00f25ae2f02075cc1d116a2952005c0eb032a03a407580f90476002a075c0eb001615242d3829502221d240dc82a08223003c030939682170f2c36f84c926a503ae00580578a92007a005c00b00320a742c785a70b7a208c3c292a700ae002c97280f915b60b7408e40578016006414e80190016169c2c785bd10461e14953882d0eaa03e402b82050fce2bac2ff811c80af0ab4549400b8016015c07585a70b1e16f441187851faa4a9c81085a70b1e16f44108fd3141a2b9496b921f052a2af2075c019009a0a6400f8489003e4d8c4108fd3243e20b43aa82ad1885015e005805701d6163c085858f0032169c2de88230f0a4a9c2348a0d016e0a6455e410b8b4e14ca075c09900af169c02b810d0b1e169c2de88230f0a4a9c00c8a0307f60a540e882d680af007c365801f0912002c00c93c716ad002e2d3805701d6002c2c785bd1042208c7e98785254e096c96b81c30641002e026800b0dce028c00f40eb80ae169c075858f0b7a2084411882d1fa61e143aa92a702164b5c18a811107f60b545584111852a487c0e68ade8217280c16a8a0081d7013400f80eb0b1e4d8c41088231fa61e1490f81cd02221012075c01f0b4e163c2de88211fa6487c41e8a6280af169c0d480570b1e16f44118785254e042c18a85a725ae0ee40e18ab7099203ac55c8ab50ca616dc33182d881d7169c36b80eb07fd042e08589f68203169c36b80eb83721c2c00c9377020216d40a7821f209a12d426b80ea83870a6400c40578352169c0e1858f0b7a208c41687850eaa4a9c0ef805707f5077e2c785a70b7a208c3c292a7105a1d544fd948f1405070e0d485a7039a023c2c785bd10461e140e188b507f9070e04785a70b1e16f44168755055a280a0d4c019009a0a642c781a9062a01340e68019278e04445a841a9803e1b2c00c93c71431026604c801880af0f1ca4f805707c5042e0e8801881572d44a8682190521026614c804c80af0e84557401f809a03e414a401980ae007c0dc85a70032023c04c8ff901560bc4085829500c22ed2085c05702160062055c05701323fe400c808f015606e40d440998032023c00f8057015606e417889390716301a00cc5a700ae007c05582431ff2026400c82950016070c0ef84c90b1e16fc4108fd3243e2b040fd831a8387015c1218ff9003e169c04c80190016070a00cc0190705026602b8ff907a616d400f80ab13fa0904a168a27039e291c19a80988487090c02b810503720a8406280ab0d9609ec02b801f057e073427180aa857f00645568451158509ee2c7827a8223169c088427b820a169c00f8057015609ec2df88230f0a04442044243803e015c12182bf0626292215fc0ab01f206542818ac30d2e0f12121c01f00ae02ac1218229057d090e00f8057048203e40ca80f106762b22120c01f07f227f2113d2890822090a085c9390155007e00f85a700ae4dbc055401f8b9a042c1e6805703723fe42c78227003e0bc4181401f879a007a113c10b00ae3fe4166410b8b9a042a0e6c5b70bcd042e02b80ab0372089c0858241039a0814281869712320bc457541cd80ae02ac113810b04820f340dc8a03039a23d4178918c84830f342d38195140e0904501410b844e015c085839b0b4e015c05583a10a4d0e6e0558a0315de0814078833b15d5042e1e68195003f007c085800e848702bc1b84227879a03e42b3804c835324e4121405780ae03e411381a911722a3a113c601044d0e2e25987d70f0a4a9a113c057032a03e42c7838b153203a617881bb073603a411342d7952624e459c42cd8bee013215fc6cb14910a86178801e8217023c0858a0683bf023c0d48315158d015e2d381df052a015c2e682bf162d077e02b82a103be2a3c49c81a883bf143426488cb10e2200c2e0854b03bd0a86166805709920b5c2c7888d03520a8459b42d7809a403c35e858f2a3e1b5c2a488250e9e106416b42cd80ae17340d48315166104461e382cc80af169c50984a124d62874438880302222854015805727c2236c51141118b4e284c935886b0f0a044414a804d254e27da088c11114250fa61f98cf4870701845564103837a040a121c2f1001d059e1dd835f048604fc15891a302ce0fa20ffcb3d070607fa205c0e1144510261d586ba880b034461e43ff809a2a321fec0d115d1007e00f800b00990fee02692d715650a862c682a087f30a54026427d84fa27fa1fbc0b917a10f56385859f0cd10ec638585a10761081615e8ff90a1a03e410243c592322b32114d23f07ed06561e2829d01f208a40478a970b16007c54c86a703290f1607c8229011e05145488a93003e1b2c54c431b95921224566422981f2007c047923f09f108162db923f0e7e0da416e86d7299d07fe9b98b3c839b0eac41187df1059039607280c7040903e6026829b009a0a7c2db873f01f2) (ReplayFast.packedGroup 6 0xe141c99057025a05dc00481fb0cc632320bbd48307f904b60dc81bb02ee062a038c03d05160a7400f81bb070a15ec1c98581037a06e41e8812d20ae05dc2a18071004a534c21080a121de32340c5c0a1035504b6145829d003e076c103852b05160e4c863829905260a7400f8585070a15ec254812d034a062a096c5d10259081e2bd85730b0214ec24b80a10cc632342ea818a83f7142ca62403d8516007c0dd839303720f4401e8d55064a0c9c036817903b714bc0fd403d803e0dac01e418b837206a201ec01f053a0a2c14c803d037206ec0bb818a835733d46428cf10b8633820c5c1b9014233d46428ce103162a2a01ec0a10079069618a8cf4807b0dac1fd401f807a0d8c0d283f3003d06960ed8cfd007a198c684857b0ae60a2c1f98cf10bae06942ae81ad035633844a38c8519920004112883483b700f42bd8573092e0fcc2ec403d870a0f4414e803d07ea076c2e881fb8cc633d468286ff1a11076e40f8299053a00f40dc84d501fe07ec0d48573193a0fec33981db264e4b3a0fdc0ff0b0a06ec1c28573072606f410382e523f641442458d15067500f60de81bb01fe00941c2839305160a6445e840503b64c9c6f5803d210a0b9420483ff193a32d40fd834d049510262bd89ac880b03fc2bd8299117a10144d683fe880b0fec64682070c2e47421ffc14502ce131c68043fd9912472464643fb9912481c6464395872a006c172418f87e6063a1fcc2d70af20bda0c7cecb1bbe063c73a405987f200ac02c43f987f201341aa816687f300ac16a427ba85a09ea1e2c09507410ec604a829f07431d041cdc66301263c521c5c48f0b0d002e00593c0812b002c04a401d801600721c1c00b083509a600582688677002c4944335801624fa049c00b01250ca60058c90800b002c0024321801631f218dc00b20cd0c56005856e8627002c9cf43058016201a181c00b15350bde0058aba85c7002c53542e18016294216ec00b176d0b660058b3485af002c56542d5801629d2166c00b15010b260058c20858b002c62742bf8016312215dc00b18810ab60058c728543002c5ae429580162d8a148c00b169509fe0058b4084fb002c510427b80162bb2131c00b18c5096e0058c5c84b3002c5e1424b801630d2121c00b14bd09060058ad6847b002c61b423b801630a2114c00b1871087e0058afe8433002c57a420f80162902102c00b179907fe0058b2483f7002c5f041f180162f520f6c00b1555077e0058b8a839b002c5bf41c380162dc20d4c00b1625065e0058b92832b002c5cc419380162eaa0b8c00b1749059e0058a2e828b002c5cf413d8016282a091c00b151104860058c12823b002c604411180162daa086c00b18ed042e0058c6e8203002c53d40f980163032077c00b17b503ae0dc8131211e07c47fb40e59bca061473c40e1924a4ca2064c5af09a20dd447140bf86a2065a027c739001648e463540138026117402740a78e1a1c3c05340ab816e02e45b740a980d6109a023c00b019100a66e98ec919ea33dc2268ccf088e113c7628ec11d8e00a48f688548053374c764844d1d8a333c01484971c9900a60fa8eb11ba63b242278ec7088e3b042268ec5199e011c014879c808f43b424a8ecc805333d467b8761209200a4752802d008e01f4765824908f24c2430f84cb0d1e13bc004866d05ed00a6a9c91bd20963894124845f020e00a405f404799ea33dc01681ed00fa389412481231052011c23d80a881330b8c090800081234904010c00b0041023e26880e480a302040288f611ed21bdc7de40818d7a206c7b08fa70dfa3daa03dc67d16a10186005848280b3002c52f834b14e9015ea338714809b002c040403386724d02015c00b1979007e0058f3e80331074424884b1fa61ef4943872e801700640e8804d0b1a0b24005802b028a006414c80f9006601342c6801f1432042c5a2404d801600ac0a28019053216dc07c801f0b4a00cc0268329169a2d5c1e5840a809b002c0a280330b1e007c2d2804d078e0384005814501f200cc026801f142e14fc50e404d8016051400f80f90056006414c80ab143100ce00c800b005608f40a28299077616dc019873d1a3a347c3ac40338e16092c0b3400b8066015c7fc80590766013402b8033032a002c00c85030d2e064c07480ef184e098c60e40598066015c7fc805900ae00cc0ca800b00c230ac1d284650325018602b8033032a0ec400c405980ae00cc07c800b003208a41078ad480af015c00c829d0065015e00580330b4e065400c804d16720f1c1d281930d2e03cc13f807b0a962cfa026c00b006603e42d3858f15a20f1ca6f84c315a500ce019804d00b20c142d380570b1a002c264937f0b7e0b845578bbf1046209c33987851faa1feca3b934d1fe204dc05886bd298e101c12c855308a900ce0e1803280b3169c019804d0e22002c0e182c51469015e04c80338016006401980eb012206a414a81d1116a0b5a019c04d00ae0c141d9801f0b4a163400584c9116a40ec2df8c250ce6208c41387851faa1feca3b934d1fe204dc05886bd298e308c203854700662e1202bc04d0016295c09e84c314b101360058019009a169c02b8a6100c20a645e240578b4e015c005808f02020164030817080b3015c04781010b4e163c005801904ea4b5c2de8aaf104e2094264876d0f56))))) (q (q (q (ReplayFast.packedGroup 6 0x2c32078c29f053605840ab80c700160ec4031801701e20adc14740f186de007427b84150c960b042ac80d2802f0dbc268811f02321c7c04f82f50d92005a04fd14f00d60cac04f852d01a5005e821801d0c960dbc26881051d823ac476181991c4a005c76240c1803a192c1b78ec880c70a7c0b9806301e101a67488ddf030a39d2031c173053e018c15b873880c7099c00582b10776055c03184f725f5018e0ab83b10ab2058400e826704be09b4339829f00d205cc184812100160ac41dd82bd09a2031c2a280c1053609240d78311073a1ce488482b5061e0bb430282b3026e052c01282d3084a049c25680790d2e066c3bf807f1fa61f641f2813f00c506be67c8ced1a0232bc231840c82e748e41d8406982420a7c03480f11da504861d8829f066201a491c80f1a75a1ce2034c00b05620eec0ab82671112468a031c81518c101161dd81f30b21005e23183048017002c0b0829f02e5002e268800b21ce1b9c0228000801701a4331811f053e05841b6829b09a25074005806301b217cc825801680d30a7c0b0836d05361344a0e894b00160a6c268941d053e05841b6806900c60994133801680d3198c8258de68017031c078800b02c2032c0ab85ad20864d2c12f81212086104405790430b5a01a40dd864c824311642678119008241f404f40f18196055c07885ad20864d2c68a846081e3032c0ab8161053e0084951859d04ce4b2c27b84f508d5018e0ab80f100c61564162406382ae03c40e6829b0dca0a7c0b0801d035e0794031812083cb055c2ac80f0839b15640b840f182c2031c14f801d039a05ec07841cd854e2d82078c01d035e15a2063c161053e48fc06381e5039a007407881af835e0d4c1a08c3c835f2e5c19e8b8e81e30a7c0ab81af03ca0584486923f128203c408f80610cc60db401440f189a203c41b9890c83cb06bc2ac8156839b03c42da84cf0196435c88b812700d642da063c0c726b20f040e680b10805073614f81af247e058422f801d018e0d5c268836d26b20f0448680f102ae049c8a184031d82118c76241af82c20a7c91f817386da025418d940e818f0584486923f02ae030414f80c702e625042ac81ae82e748fc1b680f1121a05cc37382ff039a13441b941cd812a0c6c39e8f72818f48fc48680c1053e031c0b98570835f03044868173053648fc94c829f012a008439e819503e606bc3318158835f4e6408e819528e60aea005c29f012a0a6c0ca81930016165434286730cf24a8c0b8418f85da0ac41b641898ad606240c281911d1906266ed81891b9505860ab855f0761055e0ab85970761055e17783b0827f2d4c5a78b2d0972324a09cc3a31fcd048e1e392c8822b153c426402386a2008a07cc5ab0aba11ba064c735102d023e096881c80c3032491f808f00c2311c1d289731719018607c808f00920182064d2a901f1023e91f80f91ff21344486814f00c20f3434d808f15ce439c61d8c5b022a09442a2886d20561d3c1c682470192147426c909303ee1c4401c81390c063dc442186c2811f03e47fc8c3b00c21a6c486816518b6094443587b1011e05845e7815718b10456268837505dd03e608a81d101f104567fc8095021a165491f82bf0792096c1d8952501dd01869549219247e0eb2011c5a90dae153c011404987960c02021d3ad09b60c6417886388063157429e400780620e0c0e680310086001c0e881a8800f018408a813f009200141f8870b000e0a64331834f0246096432a80b701b2437c8bc8e2c827f0454030804905320d3c17e8240822b012424340618092001c14c8005009a01841a78259022a0d0c16440619d4a01840f293f1059101869f88204808707340188049000e0a640c1813f00860c540268ea503a20182021c1c3032e0d14026804703be06a409d80b702de39ac0218e24827f060c0e6803100920a7414c813f031e077c0e181a906a204ec05b8e6b1c4a010c868869522fd063e041818306b202846e9413f80920a6417e4031839a0a740184123827e468a024c29d07e60014018c1d104f9001e14e829907a2006c00383f307de4bcc00281670092327409192970c424a9416d8009050a0a1c122803103f5048e1078167237a078c391821d024501263398048800f0a6410392972422089400283f1000e500c0f38320800f08940028299040e436c94b83f1241246dc0c78007016e38ba003d2971a1a46dc90492070036070c17b8221035e07e41418006844b0a641039211252e0a741128049841e00f433d812307720122112c207053a090c0b38299242246dc9049207252e006c11081f9050608947b78e8505963f0a112cd0d07e2063c00381af0279087633d931b10c21ecc3a88255219a02c4166848d096a1ac432b810081eb06e4142944701e9081e14e81d1009a09f20fdc3d1021e04b4161829706fa44320e6c1cd1ff20b620e6c2e1000a0b8402681cc83b73f5c98d41cd847e07341a783f3090e07320d5ce6b1ba61c6488341a588b213342d682f5043a12ba066c4cd0b3203349a5418b8b5a13343a1845920b64e9405789c482f3165c266824f29fe04b411341778a9e1072096c5e12959040e0dc810281ff19ec33c8bb280e31b14590867b16c900f649b92a1059a19f4107401f9aaa03fc00f829d05160a6401e83d100e204b40dd8393037205e486386e6825b) (ReplayFast.packedGroup 6 0x20439a80950065020605d80310216020408685af1fee018406d89ad099a0744607866f023902060859375027e02ec01883b30b2a03bc2d783cb24ae4f6402b886b1faa02041cc89ad099a30b2040c36307a60d6c331855f010104fe030802681df4dd405d803101de0ab4a338ffe8217042c39b80bb038e16ac2ae853d16b1042e5af80bb021503be09e80ee82170ecc0189471253e286c42c829d1fa64a5205dc24701761cd49188b5902162d7c58f829f28e2286a085c249029a1fdc09f8cfb053a303a05dc247021604f40778221027a03bc1d782470216025406080bb000d091e123942d0541091e2cc8735099a48c49218247053a2d6c917925710d625645af42478b32133492192310e6a033c36b8001039a40745af8a1b26fe2c7c586865505322cbc27e885a848b452c61142439742198c0d782318142020c6ee420f89b644a20a6c14d0cf219ec5ec42038abe00720fcc1d116bd04968a5803081fb0f1c10183c7024a03f49fe8b5881fb049407e8a1a824b083c07e83c707b606e40928a7907d629f40ec87d51fa6495c0628063003a03f41e38231045e07e452c4125878e0e9409283e2841f03f41e38a29041e4ff45cd420f84622c3414483db01fa0aa2101c1870faa3f4c07e83db24ae03142a08230824b1f543eb8785078e4ff4107820281fb049403080fc824b090c092806116b1090e1e3949f0faa3f4c92b806101d22d6a118c22b02020f6c015422b80c20a82113c22b1f7e089c7e3422b84561bb437c8fb284573f043778fa8844b08947df8fc70abe089e3798fb0844b3c5437686f90abe3eca110c7f70219087694e8094842f166410b84f7259d085605085fc84070f1c1d293b30216085410183e2842b4ecc082821d0fae1d544398214843b5244638421598e2042c1e383db0a6a495c062420f821604147e983db0ac649e436986d70db20314018805502ea2d62101c7d70f0a4ecc08287d51fa60f6c92b80c516b206e4031801d231e07e461641fb80c229ba0c4c189003905ce0b992fe83f3166c385855909b61b3c9d69343241903d607a8285271225020ead231038d04fe06a8691027e38ba07ec00b163d00c60188061168d00c60188c3b057e03f462580eb168d03f61d98a6501fa397462240fd968e0afc2d7853d0ab2071a018c2bf03aa00c45fc8289168d00c65a380fd1896075415f85af074e0f6c018956507c21f547e99257188e156429e40318b5e00c40e341d581fa312c5329471188903f653283c703aa0f943ea8fd324ae311c07e93fd188903f607e8b4683ab0d545c641c78dce000436b9246827b0ec401980070d360a641b081f9027a3b3480b9520827b04f40ea81c704fd04f6a16813c83f306a49ba8047285a06a20eac3b102cf0134060413da6ea011a019c1fb008e0a44060804d04fe0eac01580330f06034409e8294806700cc003413d818200140158291009a09fc19c83e905e1048e2ad84db03aa15fc2bb40c184fa04f406082d5074a01640fc81230dae08aa09ec0c105aa0e9402c820281e30ed435040c181820b8c09e80f101820b8c107824306a20f34971800f06f6059a107c1f90372001c935886b0f6207a41ae83b505621c2c9d688170d9e0df4173823704c2083c1d7825281830304003413da85a04f2104c3ab074a08ea103c063018908161e186d92591080e16a8335024607e62d481f88403016c3cd816083f7031c02341f9818e003a0fbd02505a107d61b1802083e7020c0d5409186be02420f8c3f3000907a639b821083cf09d400341e5809a034411d41cd8bca119a0e3c34f035106ee0dd8351069e07b20ddc1df06b209020d7c6532565068e3298655170d066e2cd8094833306645b98ba6833319ec33c8b6e82e3064c0e187f702e105ce12480b71475038e071814a82cb052c28c41618c6644e2093c127038e0e3c2ac80c682af02dc1fb414d98e219f45ee414b8802012c7ed413f817228ea093c0af018e439c063906503721244090c597217504765148ba116f6184c5cd40c7818e04fc1b2800702e219bc97182c481fb11640dc81a281970fcc71240c7818e041422f80fd01aa02e4031845f003a031c00280cb03a24b8c08e820504b20b7419b85df1c4a0fcc0f8411d99f60494003811c81fb03f409080db024d04fe01580c6824f0f9c0634121818e16cca2c802a81fb4b8c06380cb017216cc07e8299059208fc4d4886f0eda158207ec0cb0592018c22f801d018e074411d83130b11031e0658021018d03c60e882e0819700bc02680c783a24b8c17082e3018319bc0b340638ab6018c04fc5b3068e26b2031d2df01ee03f40a392e300c605949ba823080c7018c0b292df041206c2031c07925e24fdc9ba82bd00b20134134833b05aa0b840ec86590fb61eac119820104061a7c171405d817205c2017c00b03d100a674f8e13030a3a0a00bc56d238d00561dd805c801705841d884d1002e002c00e80cb0b3245b2005c0170bc2018c14f816106de0ec400580c702ae0a6c325802f005208549e780150012053416040298cc6192c1b78028805f0dbc26881190e3e027c86284ac802f198c031829f02c20dbc1d8800b018e055c14d801701e2126400e864b024203047608ec3005e374a090c29f02c2018c1d880f109320074325829b02ae031c005801706de476c014c1f50052)) (q (ReplayFast.packedGroup 6 0x13e0278a76821f0e1c1ca410d8112535a085c3cd04dd040621e803081fb0ecc4e58ffe81f70a8c00582a881e3033c06292b5004d03be00280c0813302642e34085810a00c206ec3570a1d03261ab8a70817706dc0bf801c815b04bc099809f83620622049c4b90061023e04a81668113066c2cd81668103022404083cd000d022602680890452020413f80c7047a153c003804d018e08f492b886f0ea221b481586d70b521a6c047824b098240340ef408f8b6a1c2c1e981b90b4211642c384d7105d0226040804d04fe0f4c1d98595011208fca38824b018e16d411e942910d61e147ea934d28ee3fc438b80b1026e1af433994c7015e10441b88fdc8113079c040c04d04fe0134104810504760f1c1f180c703a21f5406293e9047d01fe36b800e80c302240184045878e16a436b854f253500c607e804504b601843a1804501fa01fc5378093179e02dc0188c2301024eb4339808f18b1024e07e80450062308c04093ad0ce601fc53793e118b24d24047c30d180607445a7408181fa0114030825b18be1d0c047406181fa011412d808118be023c030895910d5018602280fd00c22f3c12d855918b62d3c0dc80af0b5200c46119257243a04948114081808a03f40308bcf00fe096c2ac8b4f037202bc0188c2314de4eb49f0867318b24d240e3830d2296300a030c04501fa01fc12d855918b62d3c05785a90062308c53783af016e4dfc62f83bd275a19cc0e387af07ae4e24601828520c900c607e804504b601842a2855f0ab22b9c62d85a90dae02fc0a78151006223545a7406180c206e402280fd0126317c38582bd01021af412d8597015a136c04f814b05e2056c47381dd06fe51fa056c04501fa02ec03083ab18b602b42d486d715ce07442a78351071a300c81180bf006250a434d837b029e0f5c435886d10de072c3c2902b0f76036c0e0895305e502ee030804501fa020435e825b026e04ec7ed80ad15cd024e3608081808a03f40408c5f0e16096c2cb8061037216bc049855909b6161c05d80dd0e26308c064809f15cd037626d85590d9e0ef49d6840108e6056a064c061012603f4022825b0ab206e40408c5f0e16165c2d784db0b0e02ec01883ab03ee158c1e58162817705d49af849f071d00661a8854f0dae16a400c4093808a03f462d8061015a2b9c2a786d70b52024c61183ab02760d4400c40ad81fa01140ea825a8127011407e808118be1b3c784804501fa020462f8c5b0dae16a412d80610b5e15142af8ae7038e037400083d7039e053c29b8323062e02fc61186cf1de23b3c75d835921fd020604080fd008a096c049854118b5024e0228ff110b23f4c0578595076603f403f8a6f04b6015ca148031169e300c91881b915ce4f34a728245179d023e07e804500fe29bca388c58810303f4022807f14de4d24827407f820a03f402281fb169d018602280fd169d0116047807f1fee126c047859700fe16bc0228081015a14f40309477026e024c057845907a606e42738376812702ec049808115a629643318b87034608c205dc04500c251dc047807f0b5e02b429e8545010204ec360900910be1d3c3468aa480c30204047807f01d6018453e824315ed02b6047807f01d6020400e80ad174206bc3318061046229f2056c08f00fe03ac022934d012605cc01380ad14f20a641cc9499149502b60228081003a51d45cd86630429024e7fc807f80fe2d7c0498b2f053a286c9bf8299163d024e0498a1b015a00c43378b0c815b01fc5af8081152a01142f78b3b076a51dc09b82b106ba03c49258b0d03c61ea41ac8083063d024e03f8b5f00162c344598b1e80ff023c39a807f102e2cea03fc08f0e6a020454a80450756463c09d8593037e2d649a28b1f016e01fc50d4045811e024c02280eb1676023c064804480ff4a74047404581261e3443287831fa6023c022807f263619cc1d98ff1167602ec7ff84cd163e11649a58299246e16b4597922f217a50a434d89a9202e2d6c39680310ab20d7440d407f96be011603f808f21ce023c2cb808f0f06024c077813f0dae423c0a7854f101616a428d84d7038e000418b8fd3285202bc2d781b90f1a21942c384590b5e0f4ca34908f02da3fdc056802503a22fbc607804501fe4c6a03fc08f0f0603bc847814f1fee16bc0dc880b09a201fc2e780af0922125c2c3812709ae009c2a786d728f901fe04784d10f06024c077908f029e1e34432878700fe202c7e980fb0a8a48540e3802701ba147410886d70b5230c452c80010a361a4c19184d91fe24c6c40a94291d7e1afc33386310c5503ee312808e81df024c3c68865011e020400e8af715a603bc2d7853d1fe24c6c35e8673042e150465c81c681df020454a409381261e1c3a7807f011e02049b680ef006e1af40988a9502ee2d6a077c08f01022bdc63a854f0e66053c8478b5e81271e344328783011e024c39a900901de00c49718b5e81df020457b835107560abc13b81f9181d02ee5ac929f16bd024e90a808f811e08ac080408f81020864082826906a204140408219028a02840498663010607c46fd40818176020490a80bb0102023c0e3836124064aec1db8ed3069e2e8415e86c101f64844792408f810203bc05d8081038e480c95d83b718622ef433d8f1b011e0a04096810f0dc60892077c211038d02ee1cd80818176) (q (ReplayFast.packedGroup 6 0x2240178a9281fb1d4407640898042071c4818089005e03a439c870b1516071c010934b0b32134c8b6800b005e2a341d180e91a2a0d5407d81ef1fce2a62044c1c708b200842d684d3005e03a40058117023e435c9b4864501120694143828d151603f468a8739103a1c2c38e85651bcd022601085ad038e134c08b90d70b324a249b48645023e116401780e900161ce43f781cf151e0a3434e8a8b01fa02240fe41cf81d209d407d41cb80421d0c0e341c98dae495c9108700838f0084920801c8387070c0e3817302ee38320e3ce05027e3e2a0e1ce111f4605d47c741ada4ba00820d3c1a11c1a38040e58e10834306847be813f1f0106860ea80311f4501ee03d8b1c832f001c7c0419582f6439c010417b89a200820aac1551bb105e67cb8f872a2a3a620a6cddb02e6375a096cfa902623e62080c1011efe3e640d18e0e820304047bd81891c05040608080311c15048e6ee817b1bb504767728f0d00623792088ccb30a6e1ad207bc0f702223b6c0a28eea8223066c0b18ed4821704940bf8706816f04ec040408f80420302003c1cb029a3e3a002c1ff000e02dc002867b07da0fcc088808f04fe07fc34d83a9047204940d786af106e486c08540b783fe02dc0038239075e13742b187ae8217042c14840f79dce3b5c0a88ef8819f00848ca8006803f033c00f86150605033e00e890301d2033c00f908f0e6a00744fb8a9d11364dfc7e98a8d24ae0a64353401f81d2007400f821f08b2047438585a10b520c0c0dc83d303a216d416b8fdd28d2177434d80db01ee009416783f8823b007c066c3830181007e00e85990b5a13348358485032a03340e8829d023a4d2c821916d025a42fc27280a7222e007c23f40cd832a007426685ad090a03a40918ff702f20332091c4cd0b3204749a58123034a093c3b884e0832b16b400e84cd0b3241ac07480af032a4c2c45e806d21ad0656266859920d616b43269079031505e680f81788327384c0e58e0282f7072c6ea41719c1e384c0b98e068213042402841559df2075476b4127824e37546ee81511bad049e0938edb02b63baa093c17703aa3b5208cd16526d103fe2d58dd081d3049c0b8800b02323fe459081270cf2055410e800b023206640938ff901fe05ec0c9823901d22c3a0c9c7b310c24a2c587417b80163fe458241199ff2002c08c8b05024e05c61d980ff0cf60f3434d825d024a1aaa093c21d1ff22c540938021025213442d6819307e605ec0b8801c82f726b4010412782520a7409390c5202e002c1f9917324020362093c17b0cc6049c7884193843a3fe458a811980421664269812907e6087414e800b0326048c08c41938042134c09483f3053a002c08b811f08b24da417a80fd202e0f620bdc69b01fd05c61ac8663024e01846fd4135a482008207fc02102521cd414e80ff1ff22cda07fcff9053a002c09a80ff160e2cc40aac6550126076a09ac00b1ff20a7458b8ff902520fcc14e867b160e19547ff88610ea21aac34b81198cc60084269829d00164da408c824f08b2476c07e8de6825348e40104123a03e451a08ec0d329fa194207ed1bd231209c481b40f98caa0d6436b84570a9e0de438382570f6a214a076c0f326d24d2c34b94d481d30ebc95540c3812604943584021812a008400383a08043008404a827501f60ed406180e90e6e480a074c27501f6008406183630292198c00583b5012a0c1c076873701d103b60e18193032e04741e481e3283e03f2074c363198a072401f832e818709d407c80fb005e030c07480fa81870ca40bd80ed062a030a076c17b0652065c07681ec823b070c869819281f303ec010809503d103a6003802f079a0254005811107661a6c017809501d205c419085950e2e4a440ff409787e603ea048c6bd1fb5005e0488017034e0d8c04b80f90b560d8408e898f0212433c7ed411d89b6025e0d68091002e025c1f985da812f005c3318091035a104c013894700bf05fc09286d71f4d005e04881a1035a069c02f916f002e025c9f7405f8cc602440d081ad034e0cc40c18079015e04946848e731e063a3c08e817f1622017c5a9411d8b2e19a4873405f825207643ed87d90f561d3c07d8235046609d402f815500be04a43bc877d0ee61e8c8d4870305f6330208dc11b1dd63c0c0a68eda8237046c0b981cb1da9046e77481511db1039e02080b98b2e0b7a04bc1a7034202442d781cf06fe0e2401f809705da4adc3678738812f02449188366802f16bc0e7838922de025c08d80e7002e04d2048c1dd032a4b8c0d481dd06c20244060819525c601e409180b903b21f5c3c293b3052902e60608263017204740e39276824707741af8195034e048a0cac1dd06c20244062835f035a05fc0ef8195024e1b5c781800103cb073480e41df84120cc47f340918122077601980c103ea00cc1e280c0806704140194031888a00c20eac4470061072e2218030810f021c01841c7897600c20dfc557006106be263803083471104018419b887e00c20c4c44b006105fe2a6803082ef10ec0184175887200c20b9c437006105b621a803082c710cc0184161886200c20adc42f006105462168030829b10ac0184145885200c209fc44f006104c62268030825f112401841278cb200c2092c653006104769d981e4807b19cc01e405b80b60582044c0890415) (ReplayFast.packedGroup 6 0x2c417c86fa82fb184433180c1023505ce0b285130182028400b93e5017e4bf20b2c0a1002e184433180c103664af4035811a80633c0c0188eda829b053409f81771dd1026e07980db0135051e06d80f4823f03a406d80c6822b06f48ac408f81e603b404780db09b601ce10d82aa8027045408f84db01da03cc0398147015e004c0b240e781e6036c10740ad8446060405680b8811f05ec047400581ce001208cc119000902e605c800481ff03fc002416f88260012048c091000905ae101800481c7038c002414b829600120b2c16500090486090800482cf11d400240eb81d600120afc5fb00090516237800480ab01540024143849e00120a0c763000904f639380048277240c002411f8802001208ec35b000904567ed8004806f00dc00241118ba60012084d2150009041691d800481ef439c00240f5a0d60012079c5ab000903c62e2800481df157c00240ed8aba0012074c5ad0009036e2cb8004819f16bc00240cd8e6a0012065c4cd000903262ec8004818f175c00240c38baa0012060c5d1000902fe2e78004816f172c00240b58b92001204ac59b0009024e2cc8004811f26b4002408383123e8a040c743000901665c1805928da373202cc191031a39a2026d0e30009011e2ac8004806706bc0498022805719e45184019a0b200248c04005811e00ac023813d006600640024047808e00ac00f80c70605011e015804d0102011c00c8058810304140b380c70056016604083510306041405b805903e606a202cc3f301dd009602c855d02d6050426d933d2a5e439c2cb8583091e02bc29881bd004a051c97e815e80b3016400580cc80b3020c00b85b1012a02d402c933d0ab6086c67a86e1041902d604a80c100c604f400240838ab6020c0b580af09b6160c2d881b1028e06f422e84ed0239020e0b584db267a160c37081b506c21cec10681b1037a051a03bc13f00623e0a036c1931c1d0176684813f1a09015e011804987664a7c43087510cf2030a011ca1d00da299c971800f00ae296c02e801d01820124538908f029e03ac0118a8280db015c52d805d003a0cdc157804914e204ec06080eb08fa2a0a02bc04914e203040038a67076a01740758a830b2a0ecc7fb908f00da015c291800e80af165c286805702fa1af426f81431c3a412c284405d8182012453880eb150616541d9923126ea299c007805d14b60d8c03b80570d7a157c9c1405d818248c4533804914e20f2c9ba800f01d64f645414049818216bc1ed804914b602d406280bf003a48c45338333055e01742078083149902fe1ed80b526d6031205ad2e314ce012452d805d149a4fdc05a40498182012400e923100c60082024c0c1017e2a0c9b5800f25c61b3c533814b009205bc52640bf87b61c440648a830b2a0f1c1d280c111d60e5c09b86bd1fb63f9c01340b5803a0cf41e183a51186158c102405d80920302021c03d001e010c05a89fa8087284402e8a39007a003c05f8a43078e030438581b90b3615649a18043147a08bc51a40bf80ba28e41e38357018200f44f7800e816b018c508405d818200f40078523142100f650886d7016a28e406083d301d601741ad855f0e8600f202ec0c11fee036c84783d3037216a402e8a35076a143405f82b1015e0e7407a823728d628ca05fc9fb146e0f2c22b8a24816b02d451b8a11018248c49b589fa816b0cfc4d54083829e4d9a02ec0c100ba020c4fd83ab016a290c2ca8057142248c451b40b5816a0302041c0c10106290c05ac0eb1421020e02e83510229017606086bd0d8200dc5214019a85a017400580b501820e0c1dc859f0e521af405f8081016e0eac971801901e1017602e80cf016901760058167016a0304124813d01d206ec077893300ba09b4065405d816a002c06080b702ce06ec02e808303e206aa074c01d05ee1a241c140bf816a031c00f40b581d2002c06083d701024b8c06285a90a9e1b5c05a80be81d309ec005816725c60314a1686cb048100f601e86911e3101de060807701cf165c27b84e509ea50d203bc00701ce13fc03780770211039e060904b05d602ec27580e680431b9c03f8000800f0ed41ae82b101d20304108873505620ed4057866300421a4449b80071a1a044482291da804303041088663053200848ed8110800f03043488937000d03a6825919e800f001c2e880e901da3e3c0a28f9a81db066c0a88f8681d33e047ba81631ef1001e0748007032e05cc7ba40e99efa3e8c0a88f8a8163124ca7f4089892a3eb203dc52521e500be0d18dde804303dc2e8811a80170084017807b032a047c074800b01120e941e383dd0fae1f6c3a8878516224dc407d865516c203cc076936901621a5ca5185632871002e03d800b032a00bc591411f80f6065401780e916a5045e0c7836e817b4eb4367920c811302f404440fd81fa37fc7ae816d02623d6c8858f6c817b0d6405e40fd9bfe3d640d18f5c81f3068c76d40bd811203a41ab802f161501ee0748021063a03a4044811f022e153c03d86d701f6022401780e900422c2c32a83590e0e03f4428407b823e00bc074800b163a0ebc03d8b51017a03e208fd36b0111045e044936b004202c42cd8089005e03a40058b1d075e03e4339807b275a2ce409d80190d7a1ca41c2818a81f300bc074800b163a022407c8b0a811300840e5855f01d2)))) (q (q (ReplayFast.packedGroup 6 0x516c1e9811c802f00dc017813500560384013803b02360cb4035957910aa02a437d9199005e005c09a802b013a4af40d98223079e458c1938297070209cc152403b805e00ac02084150bc2073405485750172067404c4037805e005c24a803b0cc6046c02080368077198c01d83f1023d00ee01f86910c8600bc8b9802b002e01341e882870dce07343719201057200ec686404d805613f201fc02b053213f201dc0d9033100de20a862300a100be07481450056198c017885501b6030c063849707e646640db81b5025614dc03a94ff030217b42f086b50da20142017c0db0102198c08d80e90056031c1f981b700de13fc0e680508057023c01583f3021100ae07681b502d202bc07980db09b60454032400d829a377478181751dd50016077808101b603bc0828011275a1ce407781ad01b60414008814906c63fbc0d98067013a0d8c1da80ef035a0524006803f0076001427991a30166035a00dc0470135005607781468013380c0988f82800b136c02380db01e601ca000c00b01de011c00a8005000201fc04280870dae2aa2002c015000a03bc00580a1008e036c0e681e5024e192405391210dc61ae4284800902aa04c407c400981d20014077800b0142049c004841e802b03bc00580a1000a37543318ddd033605540608de4800b0014060800b00ba049427280af0cc634240b34005800a036c026400581e202bc00284770cc600260928d08800b002c07780a1000a13d401b80f1008e007c00a8299003600bc984861f0df6002434584270cda09340818076803702846f28061010a00ac0114015854a1a440e88071005d001627b84f501de002c0578015209600141b7836d022e3ca415883851ff5005600a80af01e2347423b400581de00140e98ed2802b002c077801506de074c05080fc802b005427b84e509ea03bc00d836d0722043c1dd82e90726059a00dc015082213dc27284f5056201a41769131237a006c07d95392296161482d4069870a0e1c0b3403d807a02b4045816d1c2500f67ce8f8902ee382a00ac069008e002c06284f709ea03bc050801d209601f41b7836d102e005406a803d010636fc04680aa8107031400e803d01aa02840118083011b05647098e0b10aa022e0b180ac81074c446df403d80c2021451880230fee00f203ec0ef001602840414069808e002c27b84f501de028430c8661203a1904034904b230201f4041c00503a603f203ec0db06da045c11680d3019e0322034c6190cc218ec8858142805f00bc0188ddf02da3bea017c02f1dd900c601780310cc6070c0608fb902ee3e4a02dc0cb003900c601780310cc6070a018c0c11c3100be02d8663080e069c01780831a1a328401880f100fa123c2748068806302dc03a80b502a2060c018408383aa3c3a017c05b010600bc704408380b6068c77d407d8126032c944405b9a1a01f4045808d00b6032c07186630105038e06580b128a9016e03e805b011b368c6b786190425016e03e8d0d01c6123c07381211a1a048c8258497092a215400c808d0176016a073c07d0cc63e02071cedd01d2022c03e8d0d01c60484686801901b63e6c2c3818909ca3e8a071d04b011601f424f849d01c6215400c8f9b011a06247d184f509ee016e79c8e651f6a3d3c7db8e8100b63fac91540e388b6127424f808b00fa108402380e30107020c7cd40e38c3246040f080e302961adc15a901a811701f46868e011c22328430c808b082a036c00490592176011c24780f481173284686845901fe044c08c407d9a1a01f47008ca1011638340978e0901ce385c091c0e9091e13ea073c08b0df2383205dc0e9091e13b2045c08b0a5a02ec27b806980d205aa05dc08b0a4232846868166811732843278d0d016221546fb8ca11a1a412c27b8ded011a371c06d84f509ca03a42518e170b0e370c915849d0f1e080470a407d9a1a04c405d807d00c2022c091885501ce412c27b80db09ea13940a88e7b030a04ea0a8c0e9091e14a209dc131027e105c6868d891e923a9c7d08179094648ac3228e5f0f1e3e7c3cd90ec81cf3434073412380fa14b427b8068811702ec03e8131027e3e5c6cb8d0d01d2123c27685f080fb04c409f864f024606b47cb813b10aa0d247a5849701961254730904b1f563cd4876879d0f464124016875d00fa022c12480d51c7d04ee09f813102463e5c6cb8d0d026703cc06d84db0715048e0988d0d02d6039e05f8d89016102fe060813a8177193c0d081311ef203047c240b5819605aa058c4e502cd02b67c881311c0d027e04f80ad1c0e058470540ad831205d47c4409f9f32383c0b68f8c80ef036c07884aa80db01b403b8fa903aa3dfa04bc0971f223ddc0ea8e06812f025c0a881771c05025e709815b1f0501e61e38038805301e418581310051004600880c1001601760198663024a3be2018c13302c900460a3817b016203040088663024604940184011812e02fc05880c1241602ec33180af07e6464c12f826b002201746424011a14e0024905809f0176004405683670d4a039a008c01120e1025e05f80b10182074405a920b012e02ea05ac063016a3fb433180c10236125c373915523321ce438d8507033e01420b2c4970926217205fc01d0162198c06081251bba3c0c0c88031241639ca058c17b0c2202fc06080af02ca144c0b9858102fa) (ReplayFast.packedGroup 5 0xbc00280230766405452481d1143100860058005005e008c010802d0052013c9de8398805303a4005802d005e008c00280210b2603bc04a80c70dae00440bf812524ae0724435886d0d7a1e143a79403021a042c1cf83bf14ae0b2c01481c4805b002c00283cb02ba00b2010c00b018a002c00280631431004e38186bd0025000e005802f0046164c00a801d019a000c0df814f08da008450a40178016288a002c00b005e001400e8017008e0494019800e802f03a406d80c70016005c007802f000a00741ed8739006a010c01883bf28061af41ab8044806b00bc002801d06ae04e2019c35700f100c60178010802f0f6c00b8005005e007409281bf0cc61ce47d440178016136c0178005003a0d5c1ed870b006604940df803d0cc600d47ca8d9306d200c418b8016800b002c01f83db040e0f1c92b800510e61d541e383a500820f7a01fc00b07b600b4025804d00860e94017802307be3f9c3eb87db0fb203147ea87510e9e331c51183bf024a009401f8a1728061b649f5404d801600bc9b8802280970014020c00b067e0d2c50a942d14a900fe33980f7096a1ac201ec125037e198c7af403b819603da00bc01700a9004e1638012806b036c05e4031808e0f52016c00b078e2862014c00b02ae178c0114021819a205a00cc00b0041005e06d849302790026040801c800704a400b80a1000603bc004802900060024077805b03d6000c004801901e21514057864f005a025c654841e805b07540af402989ee006405f801c8033039474b400980060024327803d1bca193c05781d502623dec6c8801901de00a200cc0ef00f61932004c0090cc6384a004cf010cc6068c00180ef00120064014c01d09ee00a200cc1a3001236ac00180af0161000e001809f0202006401680311f3a06247094031827e04bc705402d813e040400c812d1c1d00660a081110031000e74b866300da00c401a8e0f1f52000c7d481771f1a367c0578123044d000e70781771f1a367c0d680af092e192406581331cc600748258855084e125479b8f4d1f5a00b43178279000500d601886631d2e00d40b8813f02ea3e4201ac03b00da02bc06581330246412c42a80bb02b200fc09f8df11c3600d46e4403f9f7e3cec01a8e82807732a409f8daa8063198c0368059009606fc0368e0f1f5205dc7c6930900621a8c044401f802a007a001c1d700a6005406289251c82041c05280df00061d9c0a99190806f036c334402f812603a40658001018500ae00a8ad9004f198c0df812500023c0a00bc0ef023d0056077801502de198c0408037026a00ac013801700be00bc348817f1e0d00be01781350532)) (q (ReplayFast.packedGroup 3 0x49fc003872f0ac61f643a787d70f0a00141d281c1007604dc012812516920cfc0488702800300040a34009804e007c0238027002a0022005c0ef024a198c781400780160312001c0d1000500169fe8003800a001c0758002800f002c006800f000a00bc0928011000e0062008c00b005e015c0058005005e005400e801700560d4401c83cd03a2294a006c047001602bc0178005002a00740df812501b603dc331801b1b2600dc249800c800b002c00280c5005e008400e80470cc606fc0928f02800b00a40028023009e00bc40b8011275900a6005802f000a008400e80dd1432074452483cd024a00e2011c00b0b52) (q (ReplayFast.packedGroup 2 0x28c0034003801650b4000c0090006000400580cb0db21b5c0038025168a0f1c0028b488017009c0074003801a002c017802700122a4c5a8804916ae00940928b4500061a9459c400380060ce43c3874f0025002e0138009001a2a4c003817f00150036013800d001f00bc00e400d878e061c00487d51fa6) (ReplayFast.packedGroup 0 0xc00080630015000e00480030dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31416 : (runProg 6 (evenMask 217) (s31416,get4 s31416 0) p31416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h56 h60 h63 h64 h80 h84 h88 h100 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4739,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6843,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z152,Z3990,Z152,Z152⟩,⟨(R Z1173 u24 24),Z4871,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1968,Z5960,Z1968,Z1968⟩,⟨Z2769,Z7278,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z346 103),(R Z4231 u15 15),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨(R u106 Z2183 106),(R (R Z6318 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨(R u93 Z1485 93),(R Z5338 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7754,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R Z4779 u15 15),Z997,Z997⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4026,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z4940 u84 84),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u103 Z2019 103),Z6012,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7391 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z392,(R (R Z4275 u84 84) u100 100),Z392,Z392⟩,⟨Z1404,(R Z5213 u15 15),Z1404,Z1404⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨Z3202,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z599,Z4491,Z599,Z599⟩,⟨(R u29 Z1501 29),(R (R Z5380 u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6652 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3503,Z7809,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4808,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z7021 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z4076,Z276,Z276⟩,⟨Z1315,Z4967,Z1315,Z1315⟩,⟨(R u56 Z2046 56),(R Z6098 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2959 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4324,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1421,(R Z5242 u15 15),Z1421,Z1421⟩,⟨Z2240,Z6428,Z2240,Z2240⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7566 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4536,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3572,(R Z7842 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,Z4836,Z1128,Z1128⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7153,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z4190 u15 15) u84 84),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1349,Z4996,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,(R (R Z7450 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z543,(R Z4383 u100 100),Z543,Z543⟩,⟨Z1445,(R Z5279 u15 15),Z1445,Z1445⟩,⟨(R (R Z2293 u100 100) u124 124),Z6528,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3373,Z7715,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5476,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4745,Z959,Z959⟩,⟨Z1735,Z5537,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z161,Z3996,Z161,Z161⟩,⟨(R u88 Z1179 88),Z4896,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨Z2780,(R (R Z7298 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z357,(R Z4236 u15 15),Z357,Z357⟩,⟨Z1389,(R (R Z5196 u15 15) u84 84),Z1389,Z1389⟩,⟨(R u106 Z2187 106),(R (R Z6326 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z569,Z4450,Z569,Z569⟩,⟨(R u93 Z1489 93),(R Z5346 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6612,Z2329,Z2329⟩,⟨Z3455,(R Z7775 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z4789 u84 84) u100 100),Z1004,Z1004⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2575,(R (R Z6938 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R Z4946 u84 84),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨(R u103 Z2024 103),(R Z6026 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2852 56),(R (R Z7405 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4280 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5222 u15 15),Z1409,Z1409⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨Z3209,Z7490,Z3209,Z3209⟩⟩,⟨⟨Z606,Z4496,Z606,Z606⟩,⟨(R u29 Z1505 29),(R Z5403 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6668,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3509,(R Z7822 u64 64),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z4815,Z1095,Z1095⟩,⟨Z1835,(R Z5667 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,(R Z4083 u100 100),Z286,Z286⟩,⟨Z1322,Z4973,Z1322,Z1322⟩,⟨(R u56 Z2050 56),(R (R Z6174 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u106 Z2982 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4334,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1425,(R Z5249 u15 15),Z1425,Z1425⟩,⟨(R u60 Z2248 60),Z6444,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3325,Z7607,Z3325,Z3325⟩⟩,⟨⟨Z768,(R Z4555 u100 100),Z768,Z768⟩,⟨(R u29 Z1564 29),Z5445,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R Z6763 u64 64),Z2469,Z2469⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),Z4843,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R u49 Z2688 49),(R Z7187 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4198 u15 15),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,Z5003,Z1356,Z1356⟩,⟨(R u106 Z2166 106),Z6264,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3049 u124 124),(R (R Z7454 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R Z1462 u124 124),(R Z5301 u15 15),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6540,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3392,Z7720,Z3392,Z3392⟩⟩,⟨⟨Z896,Z4674,Z896,Z896⟩,⟨(R u88 Z1637 88),Z5501,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R Z4769 u15 15),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u106 Z1756 106),Z5553,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2531 49),Z6869,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z165,Z4006,Z165,Z165⟩,⟨(R u88 Z1183 88),(R Z4924 u15 15),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2007 103),Z5986,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2784 u120 120),(R (R Z7302 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4256 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1393,(R (R Z5202 u15 15) u84 84),Z1393,Z1393⟩,⟨Z2198,(R (R Z6334 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3158,(R (R Z7475 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z580,Z4464,Z580,Z580⟩,⟨(R u93 Z1493 93),(R Z5357 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6626 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R Z7786 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u24 24),(R Z4797 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1823,(R Z5615 u100 100),Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,(R Z4055 u15 15),Z247,Z247⟩,⟨(R u93 Z1281 93),Z4954,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2028 103),(R (R Z6044 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4295 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5226 u15 15),Z1413,Z1413⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7516,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4515 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1509 29),Z5420,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6680,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3528,(R Z7831 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1116 u24 24),Z4821,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1840,Z5678,Z1840,Z1840⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7074 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4088,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1330,Z4980,Z1330,Z1330⟩,⟨(R u103 Z2065 103),Z6192,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2994 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z522,Z4351,Z522,Z522⟩,⟨(R u60 Z1429 60),(R Z5259 u15 15),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2259 60),Z6504,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,(R Z7622 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u80 80),(R Z4571 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5455,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,(R (R Z6780 u16 16) u80 80),Z2478,Z2478⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z4850,Z1140,Z1140⟩,⟨Z1954,(R Z5759 u100 100),Z1954,Z1954⟩,⟨Z2731,(R (R Z7195 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z335 103),(R Z4210 u15 15),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1360,(R Z5012 u100 100),Z1360,Z1360⟩,⟨(R u106 Z2174 106),(R (R Z6298 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3056 60),(R (R Z7458 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z555,Z4416,Z555,Z555⟩,⟨(R u29 Z1468 29),(R Z5322 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6560,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,Z7730,Z3399,Z3399⟩⟩,⟨⟨Z908,Z4687,Z908,Z908⟩,⟨(R u88 Z1647 88),Z5512,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2514 113),(R Z6805 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z4773 u15 15),Z988,Z988⟩,⟨(R Z1787 u39 39),Z5575,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6877 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4011 u100 100),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1229 88),(R Z4931 u15 15),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2011 103),Z6000,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7372,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4266 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R Z5209 u15 15),Z1400,Z1400⟩,⟨Z2211,(R (R Z6342 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3183 u61 61),(R (R Z7481 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4475 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5368 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,(R Z7802 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4802,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5645,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z7000 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4064,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),Z4960,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2042 56),Z6072,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4314,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1417 60),(R Z5236 u15 15),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6412,Z2236,Z2236⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7552,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4531,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5429,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u64 64),(R Z6708 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3538,(R Z7836 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),(R Z4828 u100 100),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5708 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z2648 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4104,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1337,Z4989,Z1337,Z1337⟩,⟨(R u45 Z2095 45),Z6212,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7446 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z536,Z4372,Z536,Z536⟩,⟨(R u60 Z1433 60),(R (R Z5268 u15 15) u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2269 106),Z6516,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3351,(R Z7696 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4598,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5464 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),(R (R Z6785 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3616⟩⟩,⟨⟨⟨Z141,(R Z3983 u15 15),Z141,Z141⟩,⟨Z1167,(R Z4859 u100 100),Z1167,Z1167⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u56 Z2748 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4216 u15 15) u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1375,Z5023,Z1375,Z1375⟩,⟨(R u106 Z2178 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3066 60),(R (R Z7462 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z560,Z4428,Z560,Z560⟩,⟨(R u29 Z1474 29),(R Z5329 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6576,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z7743,Z3424,Z3424⟩⟩,⟨⟨(R Z931 u84 84),(R Z4735 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5522 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z4740,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5532 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6847 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z158,Z3992,Z158,Z158⟩,⟨(R u88 Z1175 88),Z4874,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨Z2770,(R Z7282 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z347,(R Z4232 u15 15),Z347,Z347⟩,⟨Z1384,Z5049,Z1384,Z1384⟩,⟨(R u106 Z2184 106),(R (R Z6320 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z565,Z4447,Z565,Z565⟩,⟨(R u93 Z1486 93),(R Z5340 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7758 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R Z4782 u15 15),Z998,Z998⟩,⟨(R u103 Z1809 103),(R Z5598 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4027,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z4941 u84 84),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u103 Z2021 103),Z6016,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2841 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4276 u84 84) u100 100),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1406,(R Z5216 u15 15),Z1406,Z1406⟩,⟨Z2219,Z6352,Z2219,Z2219⟩,⟨Z3206,(R (R Z7486 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z600,Z4492,Z600,Z600⟩,⟨(R u29 Z1502 29),(R Z5384 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3505,Z7818,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4811,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5661,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z7026 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z4078,Z277,Z277⟩,⟨Z1316,Z4968,Z1316,Z1316⟩,⟨(R u56 Z2047 56),(R (R Z6110 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2971 u42 42),(R (R Z7435 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z4326,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1422 60),(R Z5245 u15 15),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4547,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6743,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3574,(R Z7847 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),Z4838,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z7157 u64 64),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4192 u15 15) u84 84),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1353,Z4997,Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z544,(R Z4384 u100 100),Z544,Z544⟩,⟨Z1451,(R Z5280 u15 15),Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R Z6532 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z7716,Z3375,Z3375⟩⟩,⟨⟨Z883,Z4614,Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5479,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z4746,Z960,Z960⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2528 49),(R Z6862 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z162,Z3998,Z162,Z162⟩,⟨(R u88 Z1180 88),(R (R Z4921 u15 15) u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,Z5976,Z1975,Z1975⟩,⟨(R Z2781 u120 120),(R (R Z7299 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,(R Z4247 u15 15),Z360,Z360⟩,⟨Z1390,(R (R Z5197 u15 15) u84 84),Z1390,Z1390⟩,⟨(R u106 Z2188 106),(R (R Z6328 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z573,Z4451,Z573,Z573⟩,⟨(R u93 Z1490 93),(R Z5347 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,Z7777,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R Z4790 u84 84),Z1005,Z1005⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R Z4947 u84 84),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨(R u103 Z2025 103),(R Z6028 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R Z5223 u15 15),Z1410,Z1410⟩,⟨Z2223,Z6384,Z2223,Z2223⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7495,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z607,Z4506,Z607,Z607⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5410 u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2409 109),(R Z6670 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3512,Z7823,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R Z4816 u100 100),Z1101,Z1101⟩,⟨Z1836,(R Z5670 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,(R Z4084 u100 100),Z289,Z289⟩,⟨Z1323,Z4974,Z1323,Z1323⟩,⟨(R Z2052 u39 39),(R (R Z6176 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u106 Z2989 106),(R (R Z7439 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4336,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1426 60),(R Z5253 u15 15),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,(R Z6448 u64 64),Z2249,Z2249⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨(R Z771 u80 80),(R Z4556 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5448,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2472,(R (R Z6764 u16 16) u80 80),Z2472,Z2472⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),Z4844,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z4200 u15 15),Z331,Z331⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨(R u106 Z2170 106),Z6268,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5305 u15 15),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6544,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,Z7721,Z3393,Z3393⟩⟩,⟨⟨Z904,Z4675,Z904,Z904⟩,⟨Z1639,Z5509,Z1639,Z1639⟩,⟨(R u113 Z2511 113),Z6800,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R Z4770 u15 15),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u106 Z1758 106),Z5554,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2532 49),(R Z6873 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z166,Z4007,Z166,Z166⟩,⟨(R u88 Z1184 88),(R Z4926 u15 15),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2008 103),Z5988,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2785,(R (R Z7303 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4258 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1394,(R (R Z5203 u15 15) u84 84),Z1394,Z1394⟩,⟨Z2199,(R (R Z6336 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨(R u93 Z1494 93),(R Z5358 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6630,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3491,(R Z7790 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u24 24),Z4799,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1824,Z5619,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4056 u15 15),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1286 93),Z4955,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z6060,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4296 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5229 u15 15),Z1414,Z1414⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7521 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4516 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5422,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2421 109),(R Z6688 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R Z7832 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),Z4824,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1842,Z5693,Z1842,Z1842⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7075 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z296,Z4099,Z296,Z296⟩,⟨Z1333,(R Z4981 u100 100),Z1333,Z1333⟩,⟨Z2071,Z6200,Z2071,Z2071⟩,⟨Z2999,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z528,Z4352,Z528,Z528⟩,⟨Z1430,(R Z5262 u15 15),Z1430,Z1430⟩,⟨Z2260,Z6508,Z2260,Z2260⟩,⟨Z3337,(R Z7626 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z776,(R Z4572 u100 100),Z776,Z776⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2482,(R (R Z6782 u16 16) u80 80),Z2482,Z2482⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z4853,Z1146,Z1146⟩,⟨Z1956,(R Z5774 u100 100),Z1956,Z1956⟩,⟨Z2734,(R (R Z7196 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),(R Z4211 u15 15),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1368,(R Z5015 u100 100),Z1368,Z1368⟩,⟨(R u106 Z2175 106),(R (R Z6300 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z3060 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4422,Z556,Z556⟩,⟨(R u29 Z1469 29),(R Z5325 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,(R Z7732 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z926,Z4703,Z926,Z926⟩,⟨(R u88 Z1650 88),Z5515,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R Z4774 u15 15) u100 100),Z991,Z991⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6882 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4012 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1230 88),(R Z4932 u15 15),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u103 Z2013 103),Z6004,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7376 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z386,(R Z4268 u84 84),Z386,Z386⟩,⟨Z1401,(R Z5210 u15 15),Z1401,Z1401⟩,⟨Z2212,(R (R Z6344 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3195,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z591 u16 16),Z4478,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5373 u84 84) u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6644,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,(R Z4803 u100 100),Z1065,Z1065⟩,⟨Z1828,(R Z5653 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7011,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z4070,Z263,Z263⟩,⟨Z1304,Z4961,Z1304,Z1304⟩,⟨Z2043,Z6080,Z2043,Z2043⟩,⟨Z2942,(R (R Z7420 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z471 14),Z4316,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1418,(R (R Z5237 u15 15) u100 100),Z1418,Z1418⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7556 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4532,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),(R Z6712 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3540,(R Z7839 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),Z4829,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5711 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,⟨Z1344,Z4991,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6216,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3009 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z537 u15 15),Z4374,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1434,(R (R Z5271 u15 15) u100 100),Z1434,Z1434⟩,⟨(R u106 Z2272 106),Z6518,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3352,(R Z7704 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5468 u100 100),Z1606,Z1606⟩,⟨(R Z2486 u80 80),(R (R Z6786 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3617⟩⟩,⟨⟨⟨Z146,(R Z3984 u15 15),Z146,Z146⟩,⟨(R Z1170 u24 24),(R Z4863 u100 100),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1963,Z5805,Z1963,Z1963⟩,⟨(R u56 Z2749 56),Z7267,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z343,(R Z4218 u15 15),Z343,Z343⟩,⟨Z1380,Z5024,Z1380,Z1380⟩,⟨(R u106 Z2179 106),(R (R Z6312 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3067 60),(R (R Z7463 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z561,(R Z4432 u100 100),Z561,Z561⟩,⟨(R u29 Z1477 29),(R (R Z5330 u84 84) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R Z7747 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z932 u84 84),Z4736,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5523,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3679,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z954,(R Z4741 u100 100),Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5533,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,Z3994,Z159,Z159⟩,⟨(R u88 Z1177 88),Z4889,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,(R (R Z5970 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2777,(R Z7286 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z353,(R Z4234 u15 15),Z353,Z353⟩,⟨Z1385,(R (R Z5193 u15 15) u84 84),Z1385,Z1385⟩,⟨(R u106 Z2185 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z567,Z4448,Z567,Z567⟩,⟨(R u93 Z1487 93),(R Z5341 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6604,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7762 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R Z4784 u84 84),Z999,Z999⟩,⟨(R u103 Z1810 103),Z5599,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4030,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z4942 u84 84) u100 100),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u103 Z2022 103),Z6020,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2843 56),(R (R Z7400 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4277 u84 84),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1407,(R Z5217 u15 15),Z1407,Z1407⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨Z3207,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z601,Z4494,Z601,Z601⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5385 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),Z6660,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z7820,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4813,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5663 u100 100),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z7030 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z4079,Z283,Z283⟩,⟨Z1317,(R Z4969 u100 100),Z1317,Z1317⟩,⟨Z2048,Z6148,Z2048,Z2048⟩,⟨(R u106 Z2978 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z499,Z4327,Z499,Z499⟩,⟨(R u60 Z1423 60),(R Z5247 u15 15),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3318,Z7583,Z3318,Z3318⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4548,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2466,(R (R Z6749 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3575,(R Z7851 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R Z4839 u100 100),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,Z5723,Z1940,Z1940⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7158,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4194 u15 15),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1354,Z5000,Z1354,Z1354⟩,⟨(R u106 Z2164 106),Z6244,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z545,Z4387,Z545,Z545⟩,⟨(R Z1460 u84 84),(R Z5283 u15 15),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2298 45),Z6536,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,Z7718,Z3385,Z3385⟩⟩,⟨⟨Z894,Z4615,Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4749,Z962,Z962⟩,⟨(R Z1737 u42 42),(R Z5546 u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2529 49),Z6864,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z4000,Z163,Z163⟩,⟨(R u88 Z1181 88),(R Z4922 u15 15),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1976,Z5978,Z1976,Z1976⟩,⟨(R Z2782 u120 120),(R (R Z7300 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,(R Z4248 u15 15),Z366,Z366⟩,⟨Z1391,(R (R (R Z5198 u15 15) u84 84) u100 100),Z1391,Z1391⟩,⟨Z2189,(R (R Z6330 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z574,Z4452,Z574,Z574⟩,⟨(R u93 Z1491 93),(R (R Z5353 u84 84) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6620,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R Z7781 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z4793 u84 84),Z1009,Z1009⟩,⟨Z1821,(R Z5608 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4043,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨(R u103 Z2026 103),Z6036,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4292 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z5224 u15 15),Z1411,Z1411⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7496,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,Z4508,Z611,Z611⟩,⟨(R u29 Z1507 29),Z5418,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3524,(R Z7829 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,Z4817,Z1112,Z1112⟩,⟨Z1837,Z5674,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4086,Z292,Z292⟩,⟨Z1327,Z4977,Z1327,Z1327⟩,⟨(R u103 Z2058 103),Z6180,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2990,(R (R Z7440 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z506 u78 78),Z4346,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,(R Z5256 u15 15),Z1427,Z1427⟩,⟨(R u60 Z2250 60),Z6496,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3331,(R Z7617 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z772 u80 80),(R Z4567 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5449,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2473,(R Z6778 u64 64),Z2473,Z2473⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),Z4847,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1948,(R Z5755 u100 100),Z1948,Z1948⟩,⟨(R u113 Z2713 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4202 u15 15),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨(R u106 Z2171 106),(R (R Z6294 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3054 60),(R (R Z7456 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5314 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7722 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z906,Z4676,Z906,Z906⟩,⟨(R u88 Z1641 88),Z5510,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R Z4771 u15 15),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),Z5557,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2549 113),Z6874,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z167,Z4008,Z167,Z167⟩,⟨Z1193,(R (R Z4927 u15 15) u100 100),Z1193,Z1193⟩,⟨(R u103 Z2009 103),Z5992,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2786 u120 120),(R (R Z7305 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4260 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1395,(R (R Z5206 u15 15) u84 84),Z1395,Z1395⟩,⟨Z2209,(R (R Z6338 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4471,Z585,Z585⟩,⟨(R u93 Z1495 93),(R (R Z5363 u84 84) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6632,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),Z4800,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4058 u84 84),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1287 93),(R Z4956 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6062,Z2030,Z2030⟩,⟨(R u49 Z2902 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R Z4306 u84 84),Z455,Z455⟩,⟨Z1415,(R Z5230 u15 15),Z1415,Z1415⟩,⟨Z2232,Z6406,Z2232,Z2232⟩,⟨Z3306,Z7547,Z3306,Z3306⟩⟩,⟨⟨(R Z616 u80 80),Z4518,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6696,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3534,Z7833,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1118 u24 24),Z4826,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1844,Z5696,Z1844,Z1844⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7076 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4100,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1335,Z4985,Z1335,Z1335⟩,⟨(R (R Z2082 u100 100) u120 120),Z6204,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7444 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z534 u15 15),Z4362,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1431 60),(R Z5263 u15 15),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2261 60),Z6510,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4583 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2483 u80 80),(R (R Z6783 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3976,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z4854,Z1148,Z1148⟩,⟨Z1957,(R Z5777 u100 100),Z1957,Z1957⟩,⟨(R u56 Z2736 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z340,(R Z4212 u15 15),Z340,Z340⟩,⟨Z1369,(R Z5016 u100 100),Z1369,Z1369⟩,⟨(R u106 Z2176 106),(R (R Z6306 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3061 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,Z4424,Z557,Z557⟩,⟨(R u29 Z1470 29),(R Z5327 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z6568 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7736,Z3417,Z3417⟩⟩,⟨⟨Z927,Z4704,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z4775 u15 15),Z992,Z992⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4014,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1235 88),(R Z4935 u15 15),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2015 103),Z6006,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R Z7382 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4270 u84 84),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1402,(R Z5211 u15 15),Z1402,Z1402⟩,⟨Z2214,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2214,Z2214⟩,⟨Z3199,(R (R Z7483 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨Z593,Z4479,Z593,Z593⟩,⟨(R u93 Z1499 93),(R (R Z5376 u84 84) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6648,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3500,(R Z7807 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4804,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5654,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z7015 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4072,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,Z4964,Z1307,Z1307⟩,⟨(R u56 Z2044 56),Z6084,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u42 42),Z4318,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1419,(R Z5238 u15 15),Z1419,Z1419⟩,⟨Z2238,Z6424,Z2238,Z2238⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7560 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4534,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5433 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3564,Z7840,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1124 88),Z4832,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5712 u100 100),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7127 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z306,Z4115,Z306,Z306⟩,⟨Z1347,(R Z4992 u100 100),Z1347,Z1347⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6224,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 Z3012 63),(R (R Z7448 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z539,Z4378,Z539,Z539⟩,⟨Z1440,(R (R Z5272 u15 15) u100 100),Z1440,Z1440⟩,⟨Z2275,Z6520,Z2275,Z2275⟩,⟨Z3357,(R Z7711 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5471 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2487 u80 80),(R (R Z6787 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3618⟩⟩,⟨⟨⟨Z147,(R Z3986 u84 84),Z147,Z147⟩,⟨(R Z1171 u24 24),(R Z4866 u100 100),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R u56 Z2750 56),(R Z7271 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4219 u15 15),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,Z5027,Z1381,Z1381⟩,⟨(R u106 Z2180 106),(R (R Z6314 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3068 60),(R (R Z7464 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z562,Z4434,Z562,Z562⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5334 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3428,Z7749,Z3428,Z3428⟩⟩,⟨⟨(R Z933 u84 84),Z4737,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z4742,Z958,Z958⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6855 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3995,Z160,Z160⟩,⟨(R u88 Z1178 88),Z4892,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1972,(R (R Z5972 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2778,(R (R Z7296 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z354,(R Z4235 u15 15),Z354,Z354⟩,⟨Z1388,(R (R Z5194 u15 15) u84 84),Z1388,Z1388⟩,⟨(R u106 Z2186 106),(R (R Z6324 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z568,Z4449,Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z5342 u84 84) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6608,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7771,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1003,(R Z4785 u84 84),Z1003,Z1003⟩,⟨(R Z1815 u100 100),Z5602,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2558 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4943 u84 84),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u103 Z2023 103),Z6024,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2846 56),(R (R Z7403 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4278 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1408,(R Z5220 u15 15),Z1408,Z1408⟩,⟨Z2221,Z6360,Z2221,Z2221⟩,⟨Z3208,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z605,Z4495,Z605,Z605⟩,⟨(R u29 Z1504 29),(R Z5388 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6664,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3508,Z7821,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,Z4814,Z1091,Z1091⟩,⟨Z1834,(R Z5666 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z7033 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4080,Z285,Z285⟩,⟨Z1321,Z4970,Z1321,Z1321⟩,⟨(R u56 Z2049 56),Z6152,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2979,(R (R Z7437 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u106 Z500 106),(R Z4332 u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1424,(R (R Z5248 u15 15) u100 100),Z1424,Z1424⟩,⟨Z2247,Z6436,Z2247,Z2247⟩,⟨Z3321,(R Z7587 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z767,(R Z4554 u100 100),Z767,Z767⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5443,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2467,Z6759,Z2467,Z2467⟩,⟨Z3578,(R Z7852 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),Z4840,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R Z4196 u15 15),Z328,Z328⟩,⟨Z1355,(R Z5002 u100 100),Z1355,Z1355⟩,⟨(R u106 Z2165 106),Z6256,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7453 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5298 u15 15),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z6538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3388,Z7719,Z3388,Z3388⟩⟩,⟨⟨Z895,Z4616,Z895,Z895⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5497,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R (R Z4768 u15 15) u84 84),Z979,Z979⟩,⟨(R u106 Z1755 106),(R Z5549 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2530 49),(R Z6868 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z4002,Z164,Z164⟩,⟨(R u88 Z1182 88),(R Z4923 u15 15),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2004 103),Z5980,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2783 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4254 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1392,(R (R Z5199 u15 15) u84 84),Z1392,Z1392⟩,⟨Z2197,(R (R Z6332 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7474 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,Z4462,Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z5354 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6624,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3488,Z7782,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1010 u24 24),(R Z4794 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,(R Z5612 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4044,Z244,Z244⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2027 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z5225 u15 15) u100 100),Z1412,Z1412⟩,⟨Z2225,Z6388,Z2225,Z2225⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7500 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4514 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5419,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2412 109),Z6676,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,Z7830,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1114,Z4820,Z1114,Z1114⟩,⟨Z1838,Z5675,Z1838,Z1838⟩,⟨Z2628,(R (R Z7073 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),Z4087,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1329,Z4979,Z1329,Z1329⟩,⟨(R u103 Z2060 103),Z6184,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u106 Z2991 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u60 Z1428 60),(R (R Z5258 u15 15) u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2252 60),Z6500,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3333,Z7618,Z3333,Z3333⟩⟩,⟨⟨(R Z773 u80 80),(R Z4568 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5454 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,(R (R Z6779 u16 16) u80 80),Z2475,Z2475⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R Z4849 u100 100),Z1139,Z1139⟩,⟨Z1951,(R Z5756 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2714 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R Z4204 u15 15),Z334,Z334⟩,⟨Z1359,Z5010,Z1359,Z1359⟩,⟨(R u106 Z2173 106),(R (R Z6296 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3055 60),(R (R Z7457 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z551,Z4415,Z551,Z551⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5318 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6552,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z7726 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z907,Z4686,Z907,Z907⟩,⟨(R u88 Z1643 88),(R Z5511 u100 100),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2513 113),Z6802,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4772 u15 15),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6875,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,(R Z4010 u100 100),Z178,Z178⟩,⟨Z1200,(R Z4928 u15 15),Z1200,Z1200⟩,⟨(R u103 Z2010 103),Z5996,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z382 88),(R Z4262 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1396,(R Z5208 u15 15),Z1396,Z1396⟩,⟨Z2210,(R (R Z6340 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7479 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4472,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5364 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6636,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3495,Z7798,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z4801,Z1042,Z1042⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4062,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),Z4957,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6070,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R Z4308 u84 84),Z459,Z459⟩,⟨Z1416,(R Z5233 u15 15),Z1416,Z1416⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7551 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4519,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6704,Z2435,Z2435⟩,⟨Z3536,Z7834,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1119 u24 24),Z4827,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u56 Z2647 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4103,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1336,Z4986,Z1336,Z1336⟩,⟨Z2083,Z6208,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7445 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z535 u15 15),Z4364,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u60 Z1432 60),(R Z5266 u15 15),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2262 60),Z6512,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3341,(R Z7632 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4584 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5462,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2484 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z4857,Z1161,Z1161⟩,⟨Z1961,(R Z5781 u100 100),Z1961,Z1961⟩,⟨(R u56 Z2745 56),(R (R Z7200 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4215 u15 15) u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1374,(R Z5019 u100 100),Z1374,Z1374⟩,⟨(R u106 Z2177 106),(R (R Z6308 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3062 60),(R (R Z7461 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z559,Z4426,Z559,Z559⟩,⟨(R u29 Z1473 29),(R Z5328 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6572,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R Z7740 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z930 u84 84),(R Z4734 u15 15),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6813,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R Z4778 u15 15),Z993,Z993⟩,⟨(R Z1791 u39 39),(R Z5588 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4016,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1241 88),(R Z4939 u84 84),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2016 103),Z6008,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R Z7387 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4274 u84 84) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,(R (R Z5212 u15 15) u100 100),Z1403,Z1403⟩,⟨Z2215,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2215,Z2215⟩,⟨Z3200,(R (R Z7484 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨Z594,Z4490,Z594,Z594⟩,⟨Z1500,(R (R Z5377 u84 84) u100 100),Z1500,Z1500⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6650 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3501,Z7808,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4807,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5657,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z7017,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,Z4074,Z270,Z270⟩,⟨Z1310,Z4966,Z1310,Z1310⟩,⟨Z2045,Z6092,Z2045,Z2045⟩,⟨(R u60 Z2957 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z488,Z4320,Z488,Z488⟩,⟨(R u60 Z1420 60),(R Z5241 u15 15),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2239,Z6426,Z2239,Z2239⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7563 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4535,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6730 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3566,(R Z7841 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1125 88),Z4833,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,(R Z5715 u100 100),Z1924,Z1924⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7147,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4116,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1348,Z4993,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6232 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 Z3018 63),(R (R Z7449 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z541,Z4379,Z541,Z541⟩,⟨Z1442,(R (R Z5275 u15 15) u100 100),Z1442,Z1442⟩,⟨(R u106 Z2281 106),Z6524,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4603,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5475,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨Z148,(R Z3988 u84 84),Z148,Z148⟩,⟨(R Z1172 u24 24),Z4870,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z5855,Z1967,Z1967⟩,⟨Z2754,(R Z7277 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R Z4220 u15 15),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1382,Z5042,Z1382,Z1382⟩,⟨(R u106 Z2182 106),(R (R Z6316 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3072 60),(R (R Z7466 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z563,Z4436,Z563,Z563⟩,⟨(R u93 Z1484 93),(R Z5335 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6588,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z7753 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z934,Z4738,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z6838 u64 64),Z2522,Z2522⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31416 ok31416)
