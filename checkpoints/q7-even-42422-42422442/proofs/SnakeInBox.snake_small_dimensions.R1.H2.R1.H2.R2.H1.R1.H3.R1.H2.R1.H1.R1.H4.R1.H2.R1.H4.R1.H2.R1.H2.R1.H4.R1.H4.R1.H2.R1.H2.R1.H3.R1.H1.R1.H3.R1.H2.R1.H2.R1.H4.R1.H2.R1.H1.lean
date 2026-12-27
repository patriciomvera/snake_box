import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s38381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 7969741115451901263886) (lf 57349)) (node (lf 8707709974640019669132) (lf 117653516124227) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 810743595673223214) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 9372026976508780085344) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 4899282953) (lf 3342691) (lf 107763145932836) (lf 4899282953)) (node (lf 103915996881045) (lf 1080987068958376032) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691524) (lf 8264961099116549947444) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140203907735783) (lf 1130511269750145062) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 114362497499206) (lf 12282159239)) (node (lf 2056363) (lf 819747496393097256) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 7896125297933001785398) (lf 1810643) (lf 1810643)) (node (lf 66528440377431) (lf 7305541231908302716936) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 100616656707719) (lf 1008905279020367907) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 7896017206044386557996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 136347495546952) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 8707836055084459556872) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335443) (lf 3260741) (lf 127552879132686) (lf 1335443)) (node (lf 1071961176664260750) (lf 112155421147203) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 9371765740242601426990) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 1130522262853320712) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3309941) (lf 7674737338654227218470) (lf 1155085)) (node (lf 11437512784544503480342) (lf 1135039060579942512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 1080962874132201524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211049) (lf 1130512371275055172) (lf 7584211049) (lf 7584211049))) (node (node (lf 156136825651212) (lf 1008913530458210348) (lf 134154378182736) (lf 156136825651212)) (node (lf 12685058221) (lf 1008898681950765096) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 9371909859828724056118) (lf 1024093) (lf 1024093)) (node (lf 140204444672183) (lf 6051198663690790535176) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57727112241161) (lf 864791188510081078) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 7527136367765052981292) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 1144052852273938504) (lf 7852564517) (lf 7852564517)) (node (lf 1148555359906676926) (lf 8707502790911056789516) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 108861583835156) (lf 10000375941)) (node (lf 925741) (lf 1144026468625399884) (lf 925741) (lf 925741)) (node (lf 62128917192777) (lf 1135002771931070510) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 1130531059214909452) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 3359103) (lf 13289062470) (lf 5301985295)) (node (lf 106115288719541) (lf 774711499716657192) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 1144013269854961716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913395) (lf 1130538759688732742) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 1135012667535720512) (lf 1843423) (lf 1843423)) (node (lf 9372058511608756486326) (lf 7969732104954111623176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1044936279962468516) (lf 1135014320695902262) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 918828887218683948) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 9298239989218691383372) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 8707610877302113878028) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 7674737329858134196246) (lf 9597689991)) (node (lf 1482805) (lf 1008923970718318659) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9298122879135705120814) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 1130538755930636302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 92369916067880) (lf 108864805060676) (lf 14161207443)) (node (lf 499763) (lf 9150368779262130241576) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 864791188845625398) (lf 15101272279) (lf 15101272279)) (node (lf 16712114419) (lf 1130534363923857512) (lf 16712114419) (lf 16712114419))) (node (node (lf 6641602578041397330052) (lf 1116999921649516590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 6715398563727063498796) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 9371909865326282195008) (lf 15101305041) (lf 15101305041)) (node (lf 136904835801273) (lf 7674728314962298044424) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3020251173) (lf 1008913531800387648) (lf 3020251173) (lf 3020251173)) (node (lf 100344827885064449117683724) (lf 9298122878036193493036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1144046255204073550) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8707800028486463782924) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 12349194254) (lf 1106053)) (node (lf 3154436111) (lf 131948912115747) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 9150395804158429397038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388457) (lf 9298276037806919712880) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368171745412) (lf 3309929) (lf 8707836070477622345764) (lf 92368171745412)) (node (lf 9002857885867424759972) (lf 1135030262339436640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 9371765743541136310324) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140203773452463) (lf 1130533259983028262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675913) (lf 94568939323436) (lf 9003056051943247773766) (lf 1543675913)) (node (lf 4362575917) (lf 864783492264230952) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9298077847537477845046) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 9076428662987640897544) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005338427527) (lf 1080962874132037667) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121538) (lf 9297969755648862617644) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990851) (lf 1080981565829988424) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 127552476479496) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 9002686729286012026900) (lf 2483101701)) (node (lf 4362461229) (lf 1008918477656555596) (lf 4362461229) (lf 4362461229)) (node (lf 5436465229) (lf 7896071250339426730030) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 630797) (lf 3408249) (lf 8707836071577133973542) (lf 630797)) (node (lf 135802505339063) (lf 1135043456478969976) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 918833285265195060) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584161873) (lf 1130533261996294212) (lf 7584161873) (lf 7584161873))) (node (node (lf 122058542596238) (lf 1116987276527599660) (lf 129756868477016) (lf 122058542596238)) (node (lf 1564735) (lf 1144006672785145896) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 9371954895824997842998) (lf 1810637) (lf 1810637)) (node (lf 140204310421719) (lf 7305577260705321746440) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7046766601) (lf 918834390481076278) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 8855301941074556616748) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1117004865827618892) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 127553281785876) (lf 13221666949)) (node (lf 925761) (lf 123151745400899) (lf 925761) (lf 925761)) (node (lf 132506252353741) (lf 8265060175009817395246) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 1130538755796418572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 122893) (lf 3473791) (lf 1107999869891428432) (lf 122893)) (node (lf 136902151184567) (lf 8855211866882985787432) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 9298122882434240004148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1130533262801600592) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 95662344003630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 9371909852132142661672) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 8855355995265201438784) (lf 1843297) (lf 1843297)) (node (lf 66528306077785) (lf 7674593206973476683784) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400875) (lf 105564055601216) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 9150503889449974857772) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 7305793435686459179020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 118757322850326) (lf 10134610055)) (node (lf 11363716799950764785684) (lf 1080981571400237142) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443449555) (lf 9298167915131978907694) (lf 16443449555) (lf 16443449555)) (node (lf 69826572574767) (lf 1130531059751780372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 172037) (lf 963862685005709347) (lf 8781587035567761784900) (lf 172037)) (node (lf 417835) (lf 810740296735686696) (lf 417835) (lf 417835)) (node (lf 136354476007638) (lf 8855301946572114755638) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028069) (lf 1130537662727225452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412526040113556504708) (lf 864790095440904244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 783720898397323308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 9298239982621621616704) (lf 876647) (lf 876647)) (node (lf 9187586568371679461560) (lf 7674737322161552801800) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7315234853) (lf 1116998268757762112) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 8855446079352376918102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 8707836057283482812428) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 107761669537806) (lf 1597573)) (node (lf 61026049777679) (lf 136347495497795) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 819750794525327406) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579048063144) (lf 1130480481410842632) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885787659) (lf 3309933) (lf 130852890460196) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 1144037459110920259) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 7896071253637961613364) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374702) (lf 16845684774) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 153933104447496) (lf 918841537910636588) (lf 134153707094086) (lf 153933104447496)) (node (lf 499765) (lf 8265006128515753967656) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1080963973643878454) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 828740405888663560) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8486322021408760414342) (lf 1116991674574110772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 7527091331768779194412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1117015860944044104) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 135249057988616) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 936849887495585812) (lf 4630618117)) (node (lf 7583686697) (lf 1080976073842098252) (lf 7583686697) (lf 7583686697)) (node (lf 6510223439) (lf 9298023799943902789678) (lf 6510223439) (lf 6510223439)) (node (lf 68727060930637) (lf 1130484879725854732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 3187075) (lf 130853024677926) (lf 112711552835717)) (node (lf 135801968418967) (lf 1144050653250650179) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 9150503893848021368884) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 13154345028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 1135014320024813612) (lf 129757942218856) (lf 303139)) (node (lf 4228309039) (lf 9150503887250951602216) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9298276005921082507318) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 81372987424776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101716168335497) (lf 963877534855512118) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 918828887084433452) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 9150548943038434689100) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 82472767504396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 9076545764274534137878) (lf 1006706695)) (node (lf 7717969971) (lf 136347495546947) (lf 7717969971) (lf 7717969971)) (node (lf 131956429430988) (lf 1008901980485697582) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091565) (lf 1130494775464869902) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 663565) (lf 136350381572163) (lf 15570763880) (lf 663565)) (node (lf 136901614280873) (lf 6641611585233067819048) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510288983) (lf 9298167918430513791028) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 16846028880) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 963865983540641827) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559225) (lf 9371954888128416448552) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 963875879145553984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 882806691161735176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 90068884478223274941366282) (lf 105558351306816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053954476615417994) (lf 1008900880974069804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 1135024762163740750) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 107761535320076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 828753601907441700) (lf 13355901063)) (node (lf 134702591025331) (lf 1135024764781297750) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443482329) (lf 9372026949020989390894) (lf 16443482329) (lf 16443482329)) (node (lf 61030076637231) (lf 1130511268676403222) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 98966046916740) (lf 1134999476013858856) (lf 127556503011396) (lf 98966046916740)) (node (lf 1548467) (lf 8264952085320225423400) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 100060793208886) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 16846274670) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 56628540203047) (lf 98966985834548) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 9150368781461153497132) (lf 13758931077) (lf 13758931077)) (node (lf 1892581) (lf 963882476215304264) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 108860778528776) (lf 1040507) (lf 1040507))) (node (node (lf 130303739125925) (lf 1144019869408149568) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 9372026947921477763116) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 9150666042126304673878) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 9003074034455920082956) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 114358739402766) (lf 1597575)) (node (lf 131404458745999) (lf 138551552344136) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 8264961095818015064110) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117024664621449384) (lf 138001058430984) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476787339) (lf 3482023) (lf 7305793449980110340134) (lf 11476787339)) (node (lf 65424633159703) (lf 1117024657037197379) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9371810779537410097204) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856946281) (lf 138004548485228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533632520) (lf 963864889196724268) (lf 8707908152260916215888) (lf 153937533632520)) (node (lf 1024061) (lf 9371810772940340330536) (lf 1024061) (lf 1024061)) (node (lf 8389402717) (lf 8265105215404137693238) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 7969633025762309292040) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 22542605918217) (lf 1144013272338382900) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9150404810258172526636) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1135039055815114824) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 7231763265011608305676) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 7674728321559367811092) (lf 9463472261)) (node (lf 4362444841) (lf 1135019264605519939) (lf 4362444841) (lf 4362444841)) (node (lf 5436448841) (lf 963865983540854830) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 1130511268005314572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112161729912970) (lf 3416479) (lf 13154844740) (lf 112161729912970)) (node (lf 9076653869361651925142) (lf 1144052856904466556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1008905279020580916) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990160) (lf 1130531063107223622) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1351843) (lf 1144021519279570988) (lf 135255903092846) (lf 1351843)) (node (lf 12953575599) (lf 1008898681950814248) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 963875879145504832) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 82472499068936) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 128105521160357) (lf 1080971125167358006) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 1080958476085690412) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041038983332) (lf 9150593979034708475980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 12349259798) (lf 4764852231)) (node (lf 12282388627) (lf 138551552344142) (lf 12282388627) (lf 12282388627)) (node (lf 12470512451469747699730) (lf 1144009971320078382) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 130307497500845) (lf 1130517865209397262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 878297596123529256) (lf 16510287990) (lf 10134659219)) (node (lf 1116994424628740264) (lf 783718699374067752) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769417) (lf 9372026952319524274228) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 1130537661385048152) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99517413499013) (lf 1080959579020197934) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 9298275998224501112872) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 1144019866924728384) (lf 15101321433) (lf 15101321433)) (node (lf 136905775325369) (lf 1044936277747367944) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1144008871808450604) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1135030259721961550) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 8707754992490189996044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73733) (lf 3195235) (lf 1044936279626416164) (lf 73733)) (node (lf 134702859493557) (lf 1144031961552699459) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443449493) (lf 819754093060210740) (lf 16443449493) (lf 16443449493)) (node (lf 69826438094895) (lf 1130534358420930582) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838921751) (lf 783720904101576748) (lf 7969930297422576746566) (lf 5838921751)) (node (lf 1564843) (lf 9371756729744811786280) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1116992771199664182) (lf 680011) (lf 680011)) (node (lf 16980549813) (lf 5239505895649074839560) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952352403462) (lf 918841538447507508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43435608825863) (lf 7084360466799689891884) (lf 43435608825863) (lf 43435608825863)) (node (lf 1876131) (lf 1135019264605519944) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 8781587002582412951560) (lf 2056435) (lf 2056435))) (node (node (lf 846771849111306380) (lf 112163272884296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 6715425586424339398702) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807456308923179341512744) (lf 9372062999808240975958) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506485) (lf 81373390077966) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8560036925811680657422) (lf 155653)) (node (lf 1062952877763625100) (lf 117660831105096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 7896017207143898185774) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404841) (lf 9298276029010826690656) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368171745412) (lf 3178857) (lf 8560181053094384680996) (lf 92368171745412)) (node (lf 134702859460773) (lf 1117015860944044099) (lf 134702859460773) (lf 134702859460773)) (node (lf 990910679371776148) (lf 8855256909476329340980) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192058031) (lf 1130517866820010022) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 8560262136579375169606) (lf 14429642887)) (node (lf 1126004373065187498) (lf 7896026211044618059816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810635) (lf 8265060179407863906358) (lf 1810635) (lf 1810635)) (node (lf 66528440377399) (lf 7674476113383164837896) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 127005875314855) (lf 1008905283517022260) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 138546787237960) (lf 1990891) (lf 1990891)) (node (lf 114852565098911132447113276) (lf 9002983960264349253640) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3293509) (lf 129751902421006) (lf 1597587)) (node (lf 1071961176664227982) (lf 112163272900684) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 864786790799114286) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 1130531058946473992) (lf 15906726059) (lf 15906726059))) (node (node (lf 106507) (lf 3252619) (lf 108862791794726) (lf 106507)) (node (lf 101717107957927) (lf 1144046257687216240) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511405016791359471638) (lf 1116991671688036404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722695761) (lf 1130517868833275972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279072875734794252) (lf 1080958476085461027) (lf 135253889826896) (lf 1279072875734794252)) (node (lf 16980091061) (lf 1080956277062434856) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 8855446061760190873654) (lf 1843421) (lf 1843421)) (node (lf 136905775440087) (lf 6124985639985762959368) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 2751766537) (lf 878307492667850806) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 864785691690139692) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 963882476215320652) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 78074720927756) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 114359142055956) (lf 11074117765)) (node (lf 532521) (lf 117653516173347) (lf 532521) (lf 532521)) (node (lf 6510223433) (lf 1144009971320029230) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 1130533258238197772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3383707) (lf 972891881070067792) (lf 11745222795)) (node (lf 101717107974313) (lf 7527046293573482151976) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 8265105214304626065460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852679251) (lf 16845946950) (lf 7852679251) (lf 7852679251))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 8855401018067335692328) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1144019866924679232) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 8707601867903835865096) (lf 2039929) (lf 2039929))) (node (node (lf 1044928033423917192) (lf 1144014371850010678) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 7896125292435443646508) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 9372026965513663807564) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 91268860657676) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 7969885235038023893014) (lf 10134560903)) (node (lf 64324987297813) (lf 1008923977362178134) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9371909855430677545006) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 16845488142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 945853788350218387) (lf 107213658587176) (lf 7969930296323065118788) (lf 945853788350218387)) (node (lf 1007677) (lf 9297942731852075089960) (lf 1007677) (lf 1007677)) (node (lf 16711885015) (lf 7527136373262611120182) (lf 16711885015) (lf 16711885015)) (node (lf 16980549875) (lf 1130537662458789992) (lf 16980549875) (lf 16980549875))) (node (node (lf 8412526040113757855906) (lf 1135002774548742190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 15101272273) (lf 8855446067257749012544) (lf 15101272273) (lf 15101272273)) (node (lf 1121531563521933528) (lf 7969876220142187741192) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7315234859) (lf 1080969474624847936) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114947084) (lf 9371909854331165917228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1135043453861691470) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 9076734909961325903884) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 7305793436785970806798) (lf 1138821)) (node (lf 7449468967) (lf 131948912115779) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 9297969756748374245422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899561) (lf 9372063014101892137072) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11275411590) (lf 3178861) (lf 118758262374436) (lf 11275411590)) (node (lf 9002857885867424759956) (lf 1135030259721961539) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854576788) (lf 864790089333997620) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1144046262788374758) (lf 1130534359494672422) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5972877333) (lf 107213927022636) (lf 127556637229126) (lf 5972877333)) (node (lf 532541) (lf 7527136365566029725736) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 9371864823832450269238) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 76974940848136) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6715398561535624495238) (lf 1080962877555081268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 9371756731943835041836) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990819) (lf 1117010363385823304) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 129751499767816) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 82473304375316) (lf 4630585349)) (node (lf 385069) (lf 1008918473160097859) (lf 385069) (lf 385069)) (node (lf 62127843434569) (lf 8265006131814288850990) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 1130538755527983112) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 3424633) (lf 8781623047872106397734) (lf 5167751181)) (node (lf 101717107859607) (lf 1135043453861691459) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 7896125296833490157620) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 1130534361507938372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1843393) (lf 1116987273641484332) (lf 130856380121176) (lf 1843393)) (node (lf 4362592311) (lf 7896125290236420390952) (lf 4362592311) (lf 4362592311)) (node (lf 2072797) (lf 9150666024534118629430) (lf 2072797) (lf 2072797)) (node (lf 140204310421687) (lf 7674512142180183867400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101716168335525) (lf 918841538581725238) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1144026463994495052) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 9003074038853966594068) (lf 13221798021)) (node (lf 1466419) (lf 123158389325902) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 8855355985369596788782) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057823949) (lf 9396248588) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 122889) (lf 3506559) (lf 13960151120) (lf 122889)) (node (lf 136901614297257) (lf 9150359772062875484200) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 9371909858729212428340) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1130534362313244752) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 107214061240366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 9150503900445091135552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988264583256) (lf 7969741112153366380552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3154485291) (lf 105557948653632) (lf 3154485291) (lf 3154485291)) (node (lf 99740291179273090748661770) (lf 9298077842039919706156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798663) (lf 1008923970718318670) (lf 7986798663) (lf 7986798663)) (node (lf 3522841) (lf 7969876222341210996748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 127553416003606) (lf 11208351879)) (node (lf 11363716799950764670996) (lf 1117010366271782998) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564352149) (lf 9371954891426951331886) (lf 14564352149) (lf 14564352149)) (node (lf 62129856700463) (lf 1130533258775068692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 434197) (lf 963862690173468712) (lf 114362363281476) (lf 434197)) (node (lf 1007667) (lf 7527082322370501181480) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 9150449851752004452406) (lf 778333) (lf 778333)) (node (lf 16980582645) (lf 16846258284) (lf 16980582645) (lf 16980582645))) (node (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 7895990184446622285868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 9372026958916594040896) (lf 942183) (lf 942183)) (node (lf 1121531562716496056) (lf 7969885227341442498568) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7315234829) (lf 1116999922857476160) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323595) (lf 9371954890327439704108) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500738633) (lf 9150593984532266614870) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326247) (lf 9076770938758344933388) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 7969885230639977381902) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 136352529055816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 7527091332868290822190) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461608) (lf 1130481580922486792) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9814001136676590682123) (lf 3342701) (lf 134151425392676) (lf 9814001136676590682123)) (node (lf 1499191) (lf 1144037463741677664) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8855301945472603127860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788341934) (lf 138001864130628) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1261056275651919880) (lf 94568939372588) (lf 135253218738246) (lf 1261056275651919880)) (node (lf 8389107765) (lf 8855301938875533361192) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 1116992771199713334) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69826975031351) (lf 7231763262812585050120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322024707295297670) (lf 1116991671687995444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 7896026213243641315372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 1135030259721961544) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529086) (lf 5534662810227242549260) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 972878684514615316) (lf 2483200005)) (node (lf 532527) (lf 1117004865827602499) (lf 532527) (lf 532527)) (node (lf 7583965263) (lf 9371810776238875213870) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930605) (lf 1130485979237498892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 3219847) (lf 891820490707484740) (lf 94567463469188)) (node (lf 135801968320663) (lf 1144050657881211000) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9298077846437966217268) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 16845930564) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 319523) (lf 1144008871808172067) (lf 130857453863016) (lf 319523)) (node (lf 8523341879) (lf 9298077839840896450600) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 9372080996614564446262) (lf 6510338127) (lf 6510338127)) (node (lf 140204310192311) (lf 828744803935240200) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128105521160359) (lf 1008913531129298998) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 94563235069996) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 9298122895628379537484) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 6125057699778824273932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 891813891356016662) (lf 2617319431)) (node (lf 12282405043) (lf 136352529055822) (lf 12282405043) (lf 12282405043)) (node (lf 16107962577) (lf 1080959575597367342) (lf 16107962577) (lf 16107962577)) (node (lf 132507057627309) (lf 138001058480142) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 663561) (lf 774711505823563816) (lf 15839199340) (lf 663561)) (node (lf 136902151184553) (lf 6715398561528040243240) (lf 136902151184553) (lf 136902151184553)) (node (lf 66526426882121) (lf 9371954894725486215220) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867123) (lf 1130531064315183192) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125905692598437) (lf 1008901984982138926) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 9150666016837537234984) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 1080969471202017344) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554745) (lf 891813890416492552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745468587) (lf 107215269249088) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1080958476085739564) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1144031961552699470) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 7674737324360576057356) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7305658340891777351716) (lf 13356032135)) (node (lf 99517816152213) (lf 1135024762163740739) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836757) (lf 9298276001523035996206) (lf 14832836757) (lf 14832836757)) (node (lf 69826438291535) (lf 1130512368188047382) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 129755526299716) (lf 1237015)) (node (lf 1548459) (lf 8855247895680004816936) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 963870381587365942) (lf 778323) (lf 778323)) (node (lf 16712114357) (lf 1130538762775740532) (lf 16712114357) (lf 16712114357))) (node (node (lf 88858040197222780681601030) (lf 98960878886964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 9297942734051098345516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 1008918473160097864) (lf 1925349) (lf 1925349)) (node (lf 1007723) (lf 7969930263337716285448) (lf 1007723) (lf 1007723))) (node (node (lf 103915460010125) (lf 1144019866924638272) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 9298276000423524368428) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 9298239994716249522262) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375413) (lf 129751768203276) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 8560262105793049591822) (lf 1204363)) (node (lf 855780147877691534) (lf 139648916504648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 8855256906177794457646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 1130511267736879112) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3178869) (lf 7674728331454972461094) (lf 13624270987)) (node (lf 11437512784544503578662) (lf 1117024662070427760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 918833285130944564) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 138004682702958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 156134677839884) (lf 1008900880973791267) (lf 127557308317776) (lf 156134677839884)) (node (lf 12953559221) (lf 918826688061177896) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 8855401025763917086774) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 8559928836122088685576) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 57727112241189) (lf 1144013269854871604) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 9297978762848117375020) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1144046255204073544) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678942) (lf 7305550241306580729868) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 107762072190996) (lf 10000343173)) (node (lf 368681) (lf 1135019269370642508) (lf 368681) (lf 368681)) (node (lf 62128917192781) (lf 1008901980485648430) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 1130512367516958732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 3441021) (lf 936857586492899398) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 6420241649148895789096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1080962874132250676) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124957392) (lf 1130533262130511942) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1368227) (lf 810743593928343587) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 1116985074618318888) (lf 1581247) (lf 1581247)) (node (lf 8523604047) (lf 1008911876090298432) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968232630) (lf 828752500516749320) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 128104447385737) (lf 1116992774085738550) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 1116987273641525292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7231871351402665394188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 7305793441184017317910) (lf 2617434119)) (node (lf 16308953267) (lf 139648916504654) (lf 16308953267) (lf 16308953267)) (node (lf 1761491) (lf 8265105211006091182126) (lf 1761491) (lf 1761491)) (node (lf 139104127393965) (lf 1130531059349127182) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 810740302842593320) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 1116998273120780456) (lf 7895990182247599030312) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510288969) (lf 9298276004821570879540) (lf 6510288969) (lf 6510288969)) (node (lf 66528306044981) (lf 14496522328) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 125906229502117) (lf 1080959575597277230) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 9372062974519473537064) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 8855401031261475225664) (lf 15101321425) (lf 15101321425)) (node (lf 136905641238745) (lf 1107986672530669576) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 8265105209906579554348) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1144037459110920270) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 108861046964236) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335881) (lf 3228003) (lf 12349374500) (lf 335881)) (node (lf 101716973625493) (lf 1144031966183538774) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482309) (lf 7527091336166825705524) (lf 16443482309) (lf 16443482309)) (node (lf 110620845065368920025317422) (lf 16845553686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282159251) (lf 878297596391964716) (lf 8560226107782356140102) (lf 12282159251)) (node (lf 2056383) (lf 7084369471799921393704) (lf 2056383) (lf 2056383)) (node (lf 1007691) (lf 1135007169977581622) (lf 1007691) (lf 1007691)) (node (lf 16443547829) (lf 5460866824533992112136) (lf 16443547829) (lf 16443547829))) (node (node (lf 100617059377319) (lf 98961281417251) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 810742495758942252) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 1144026463994478664) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 9076734907762302648328) (lf 2056427) (lf 2056427))) (node (node (lf 1062952877763674276) (lf 5235081283) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 7084360467899201519662) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 9372081014206750490710) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 82472901722126) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 91268994875406) (lf 286725)) (node (lf 1433647) (lf 123151745351747) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 8264952088618760306734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915945) (lf 9372063005305799114848) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9195012228) (lf 3211625) (lf 108862657576996) (lf 9195012228)) (node (lf 134702322458773) (lf 1117015865977405536) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854691476) (lf 9150404814656219037748) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 140203907735727) (lf 1130522264866586662) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429905047) (lf 864785690951942188) (lf 9076770970644182138950) (lf 14429905047)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 8855355989767643299894) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 7969624018563054534664) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 8855247897879028072492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 139646433083464) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 9076770936559321677832) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 130851414065166) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 963882476215304227) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 7527136368864564609070) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943819) (lf 1130533257969762312) (lf 16040943819) (lf 16040943819))) (node (node (lf 106501) (lf 3342711) (lf 8560226090190170095654) (lf 106501)) (node (lf 135802102669491) (lf 1144046255204073539) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 1135006070465953844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194665) (lf 1130522266879852612) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237135) (lf 1080958479508570156) (lf 127557845188696) (lf 1237135)) (node (lf 16980091053) (lf 1116985074618269736) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 9150593966940080570422) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 828743704423596040) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7046766629) (lf 100060390514742) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 7896071249239915102252) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1008918473160114252) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3440975) (lf 8707836061681529323540) (lf 13221601413)) (node (lf 7583834153) (lf 117658683621454) (lf 7583834153) (lf 7583834153)) (node (lf 7583965257) (lf 918829986730311726) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639725) (lf 1130534357749841932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222791) (lf 3408255) (lf 1044949475108126800) (lf 11745222791)) (node (lf 136901614297269) (lf 7895981175048344272936) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076770979996205891734) (lf 8855401024664405458996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 1130522267685158992) (lf 16577896691) (lf 16577896691))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 918839882334961728) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 90169080578056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1044936279962468488) (lf 1144014369366499382) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996939) (lf 8265060173910305767468) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 9298276018015710412876) (lf 7986864231) (lf 7986864231)) (node (lf 3375385) (lf 936849886958714892) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 108861718052886) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 1080981565829988387) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 8855446057362144362542) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 738671711003901972) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 918826693899681832) (lf 8560226106682844512324) (lf 1220629)) (node (lf 516147) (lf 9371729708147047514152) (lf 516147) (lf 516147)) (node (lf 136904298930391) (lf 864791189248278582) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576181) (lf 16846225512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 783720897994670124) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 9298167925027583557696) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1121531563521933496) (lf 8560172030501967134728) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 59926403964965) (lf 1080969471201927232) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939107644646129676) (lf 8855446056262632734764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 1144050653250650190) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 114358605185036) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7969876223440722624526) (lf 1204357)) (node (lf 7449468943) (lf 131954482479176) (lf 7449468943) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 9371756733043346669614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 9372081028500401651824) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11275411588) (lf 3195245) (lf 127554355527716) (lf 11275411588)) (node (lf 9002839869819446395028) (lf 1135030264486920288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7527136372163099492404) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 1130537658029604902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972877321) (lf 918828887084204067) (lf 129755660517446) (lf 5972877321)) (node (lf 8389140541) (lf 864783492666884136) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 963870381587415094) (lf 1728715) (lf 1728715)) (node (lf 69826975260727) (lf 6051171642093026263048) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322024707362447522) (lf 1080962874132160564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 126457193447558) (lf 7084369473998944649260) (lf 126457193447558) (lf 126457193447558)) (node (lf 8929278100447367282850) (lf 1135024762163740744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 130851011411976) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 9002749779680795328532) (lf 1409392645)) (node (lf 7583686701) (lf 1008918479804039244) (lf 7583686701) (lf 7583686701)) (node (lf 5436465225) (lf 8855301942174068244526) (lf 5436465225) (lf 5436465225)) (node (lf 68726792478797) (lf 16845438984) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167751181) (lf 3449251) (lf 118758396592166) (lf 5167751181)) (node (lf 135802102669479) (lf 1135043458626453624) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 8265060178308352278580) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107217) (lf 1130537660042870852) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1835200) (lf 1116999921515298860) (lf 134154915053656) (lf 1835200)) (node (lf 4362592303) (lf 8265060171711282511912) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 9298239977124063477814) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 8559955857719852957704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 92919941079177) (lf 107214598160438) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745221) (lf 9298023798844391161900) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 8265105227498765598796) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 7305649325995941199894) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 131948912164931) (lf 3691421747) (lf 3691421747)) (node (lf 15034097868) (lf 9371864819434403758126) (lf 15034097868) (lf 15034097868)) (node (lf 132507057823917) (lf 16845471756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663567) (lf 3539327) (lf 1108004267937939544) (lf 663567)) (node (lf 106115288703145) (lf 9297933724652820332584) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 8855446060660679245876) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 918829986596020270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 9150593959243499175976) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 9298077853035035983936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164312) (lf 8560036922513145774088) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3154468875) (lf 918839882200670272) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 9371864818334892130348) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1080981565829988430) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9003074039953478221846) (lf 13355835527)) (node (lf 101716973740197) (lf 1117010363385823299) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443400389) (lf 9150666020136072118318) (lf 16443400389) (lf 16443400389)) (node (lf 69826438324303) (lf 1130534358286712852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12147925139) (lf 1008898686447255592) (lf 8560262135479863541828) (lf 12147925139)) (node (lf 11585104751533025017898) (lf 810740297138339880) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761939) (lf 9371810780636921724982) (lf 761939) (lf 761939)) (node (lf 139104933028021) (lf 1130537662861443182) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30239724216359) (lf 878307492533633076) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512599404548) (lf 8264925065921484406828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942187) (lf 9372062987713613070400) (lf 942187) (lf 942187)) (node (lf 1121530463204868280) (lf 8560181037701221892104) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 59926403915789) (lf 1135012670153392192) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 9150666019036560490540) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731139051561) (lf 9298167937122211463254) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326251) (lf 118756651761676) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 8560181040999756775438) (lf 1204359)) (node (lf 131403384971407) (lf 138549404860488) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 819750794927980590) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117020816129425576) (lf 1130485978969063432) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9597722763) (lf 3285391) (lf 1044936279760633894) (lf 9597722763)) (node (lf 30239992635415) (lf 1117024657037197347) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 9150449850652492824628) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144045712696983726) (lf 138003206307928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 153937533648916) (lf 107213927071788) (lf 8560262142076933308496) (lf 153937533648916)) (node (lf 499757) (lf 9150449844055423057960) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 1135007169977630774) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 7305550239107557474312) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1384489) (lf 1135006073083625524) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 8264961094718503436332) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1144037459110920264) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 6051171644292049518604) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 12349243412) (lf 4630683653)) (node (lf 7583834159) (lf 1117004870861127756) (lf 7583834159) (lf 7583834159)) (node (lf 53331750395977) (lf 918829986596061230) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 1130494775330652172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112159649513604) (lf 3375485) (lf 936856486981271620) (lf 112159649513604)) (node (lf 7010591510958326464662) (lf 1144052854756982908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 9371864822732938641460) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 1130517868967493702) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 352291) (lf 1144008874291871788) (lf 134155988795496) (lf 352291)) (node (lf 8523341871) (lf 9371864816135868874792) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 918839882200711232) (lf 8523620447) (lf 8523620447)) (node (lf 135805189939383) (lf 7969669054559328321544) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 128104447402121) (lf 1080963977066709046) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852041) (lf 963864884029227052) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 9371909871923351961676) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 972878684648833046) (lf 4764803079)) (node (lf 12148170899) (lf 138549404860494) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 1116988373153202222) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590605) (lf 1130511268139532302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080049508360) (lf 774711499381112872) (lf 15973417070) (lf 1225023080049508360)) (node (lf 864792845495992488) (lf 7084333443002902364200) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973401673) (lf 9150666023434607001652) (lf 5973401673) (lf 5973401673)) (node (lf 66528306159669) (lf 1130533263338471512) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 99517145063557) (lf 1008901980485607470) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 9298239969427482083368) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 1116998268757852224) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456473) (lf 936849886690279432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11611234443) (lf 963875879145439267) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1116987273641574444) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 1080987063388209230) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 7969885229540465754124) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3539297) (lf 7969741127546529169444) (lf 1122313)) (node (lf 103916265447589) (lf 1135024766928781398) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449541) (lf 9372062977818008420398) (lf 16443449541) (lf 16443449541)) (node (lf 69826438291503) (lf 1130522263792844822) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691175955) (lf 1144006675268616232) (lf 130855037943876) (lf 3691175955)) (node (lf 2056381) (lf 9150395800859894513704) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1008906378532159542) (lf 778315) (lf 778315)) (node (lf 16980549861) (lf 16846323828) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811084653856798556166) (lf 107214463893556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1080976068271767624) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 8560226073697495678984) (lf 2072827) (lf 2072827))) (node (node (lf 130304812884133) (lf 1144021520621748288) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9372062976718496792620) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820872) (lf 9372026971011221946454) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391797) (lf 135249326424076) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 8781623034677966864398) (lf 1335435)) (node (lf 1071961176664260774) (lf 139646433034307) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 9150404811357684154414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 1130512367248523272) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3195253) (lf 8560172046994641551398) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 1135039058432458864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 98961281581108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211053) (lf 138005085356148) (lf 7584211053) (lf 7584211053))) (node (node (lf 156136825323532) (lf 1008900885470511148) (lf 129756331606096) (lf 156136825323532)) (node (lf 12953559213) (lf 92364211814440) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 9150548930943806783542) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 8707502788712033533960) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 2751782921) (lf 1144021519816441908) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 9371765739143089799212) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 1135043453861691464) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443678910) (lf 7674485122781442850828) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7674737328758622568468) (lf 11074084997)) (node (lf 532525) (lf 1144026466477916236) (lf 532525) (lf 532525)) (node (lf 6510223437) (lf 1080959575597318190) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091627) (lf 1130517865075179532) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112161729912964) (lf 3506557) (lf 972886383511928902) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 6641602578033813061672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1116991671688085556) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506990739664) (lf 1130534361642156102) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1400995) (lf 810743601377476654) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1134999473396236328) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 1080969471201968192) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 7231862342004387381256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 128105521160329) (lf 1116999922186387510) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 1135001672419442732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 9371954907919625748556) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 7305658327697637818380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 7674728322658879438870) (lf 4764917767)) (node (lf 16308920467) (lf 139646433083459) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 8855401021365870575662) (lf 1990867) (lf 1990867)) (node (lf 9298240007368016167116) (lf 1130533258372415502) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 864783498371137576) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 1116998273120764072) (lf 8264925063722461151272) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8120967257) (lf 9372062981116543303732) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681444) (lf 16846094424) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 125905692565637) (lf 1080971124630487086) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 9372080988917983051816) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 9150548936441364922432) (lf 123709890961617) (lf 123709890961617)) (node (lf 136905641238713) (lf 12349145096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 8855401020266358947884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1117024657037197390) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7969930265536739541004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598025) (lf 3260771) (lf 7305793448880598712356) (lf 598025)) (node (lf 134702591025317) (lf 1080987066810892384) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832672917) (lf 819754093462863924) (lf 14832672917) (lf 14832672917)) (node (lf 140203907735787) (lf 16845668388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 810742501865848876) (lf 8707800060372300988486) (lf 14429642899)) (node (lf 1466539) (lf 819747495990444072) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 1144014369366540342) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513076) (lf 828739306377019400) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96218610196615) (lf 107214463942708) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834057990151) (lf 7527082324569524437036) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 117653516173384) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 114358336749576) (lf 2072701) (lf 2072701))) (node (node (lf 1062944631225090188) (lf 13086867528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 810743595270570030) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487591464) (lf 9150666047623862812768) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 7231862345302922264590) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 936849887092932622) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 123158389325896) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 8855247898978539700270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 9372081019704308629600) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368171745412) (lf 3228009) (lf 114360215797796) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 1135030259721961507) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070428668052) (lf 9297978767246163886132) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 94562832187427) (lf 118760544075846) (lf 963870385950048390)) (node (lf 4362575925) (lf 9371765736944066543656) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 9150503894947532996662) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 8559919828922833928200) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 9150395803058917769260) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1008923970718318664) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 118756383326216) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3162439) (lf 135249460641806) (lf 1089541)) (node (lf 3154485289) (lf 963882476215304259) (lf 3154485289) (lf 3154485289)) (node (lf 62127843434573) (lf 864786791201767470) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943787) (lf 1130534357481406472) (lf 16040943787) (lf 16040943787))) (node (node (lf 368653) (lf 3375481) (lf 114360350015526) (lf 368653)) (node (lf 105015777091751) (lf 1144046259834699888) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 1144013269854912564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584194641) (lf 1130531062973005892) (lf 7584194641) (lf 7584194641))) (node (node (lf 1826959) (lf 1080971124496269356) (lf 9003074076237361938520) (lf 1826959)) (node (lf 1135012671898681516) (lf 1134999473396187176) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980386013) (lf 9298167919530025418806) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 7231790284410349322248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112224777) (lf 107214598111286) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 8265006130714777223212) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 1080976068271784012) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 118757188632596) (lf 11074183301)) (node (lf 925737) (lf 117653516173379) (lf 925737) (lf 925737)) (node (lf 7584096337) (lf 7896125293534955274286) (lf 7584096337) (lf 7584096337)) (node (lf 130307900154029) (lf 1130537656284774412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 3441023) (lf 1062963873617641552) (lf 95667109314694)) (node (lf 106115288719529) (lf 8264916056523206393896) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 9150548929844295155764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 1130531063778312272) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044227608610) (lf 95668450951214) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9298122875837170237480) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 7896125303430559924288) (lf 2089183) (lf 2089183)) (node (lf 66528440295513) (lf 828753600028393480) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1044936279962452104) (lf 1144021519950659638) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181295691) (lf 8855355984270085161004) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 9372062994310682837068) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 12349177868) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 114359276273686) (lf 13355786375)) (node (lf 11363716799950764785700) (lf 1080981565829988419) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564352197) (lf 9150593962542034059310) (lf 14564352197) (lf 14564352197)) (node (lf 69826572574799) (lf 138001058529300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 172051) (lf 918841537642201128) (lf 8707800059272789360708) (lf 172051)) (node (lf 1007679) (lf 7084360464600666636328) (lf 1007679) (lf 1007679)) (node (lf 16711950553) (lf 7896071254737473241142) (lf 16711950553) (lf 16711950553)) (node (lf 16443662517) (lf 1130534364192292972) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526037914533249156) (lf 819754099167117364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 7527055302971760164908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 843877) (lf 9150666030031676768320) (lf 843877) (lf 843877)) (node (lf 1121531563521802424) (lf 107761266884616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3020201997) (lf 1116998271643877440) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 9150593961442522431532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1144052852273938510) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8560262104693537964044) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 8560172033800502018062) (lf 1335429)) (node (lf 61026049810471) (lf 136350381572168) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898083468) (lf 7084369475098456277038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117024664621465828) (lf 9372081032898448162936) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1006739467) (lf 3244397) (lf 9003074047650059616292) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 1144037461594194016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 864790089736650804) (lf 48934106587207) (lf 48934106587207)) (node (lf 1080995317913796782) (lf 1130538757541249062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5972860937) (lf 918828892922937388) (lf 130855172161606) (lf 5972860937)) (node (lf 4094074925) (lf 7896071247040891846696) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1008906378532208694) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 6124958618387998687240) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8486285992611741450374) (lf 1080971125033140276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 819749695013699628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1144031961552699464) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 134149546344456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 9002758786880050085908) (lf 2483134469)) (node (lf 385065) (lf 1080976068271767619) (lf 385065) (lf 385065)) (node (lf 62128917192783) (lf 9150449847353957941294) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792478765) (lf 1130481581190922252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835723) (lf 3539321) (lf 127554489745446) (lf 112711552835723)) (node (lf 135802102669463) (lf 1144050655733727352) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 8855355988668131672116) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 1130538759554515012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1335331) (lf 1135001675037114412) (lf 135254426697816) (lf 1335331)) (node (lf 8523358271) (lf 8855355982071061905448) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 9372026953419035902006) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 9002677715489687502856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 128104447402149) (lf 963870386754863158) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 9371810775139363586092) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 8855401037858544992332) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 81373255860236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3359063) (lf 9076536757075279380502) (lf 1105927)) (node (lf 3691405331) (lf 131954482479182) (lf 3691405331) (lf 3691405331)) (node (lf 16107839692) (lf 963865983540903982) (lf 16107839692) (lf 16107839692)) (node (lf 139104396091597) (lf 1130485979371716622) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 106505) (lf 131954482479139) (lf 14497022040) (lf 106505)) (node (lf 136902151184565) (lf 9371720700947792756776) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769431) (lf 9150593965840568942644) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056519836713138) (lf 1130538760359821392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413531813) (lf 107214061289518) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 9298167911833444024360) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 9371864829330008408128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988264484952) (lf 91268592222216) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7181033515) (lf 918841539252813888) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 963864884029276204) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1117010363385823310) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 8707745985290935238668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 135249997512726) (lf 11208417415)) (node (lf 101716973740181) (lf 1117010368419266646) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161584277) (lf 9298239972726016966702) (lf 14161584277) (lf 14161584277)) (node (lf 69826438324271) (lf 16845537300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925125) (lf 1008913530189774888) (lf 118760409858116) (lf 12147925125)) (node (lf 1564861) (lf 7896017203845363302440) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 918834384642572342) (lf 761931) (lf 761931)) (node (lf 16712114405) (lf 1130538762373087342) (lf 16712114405) (lf 16712114405))) (node (node (lf 30239724199943) (lf 98960878764067) (lf 30239724199943) (lf 30239724199943)) (node (lf 15369609413) (lf 8855220876281263800364) (lf 15369609413) (lf 15369609413)) (node (lf 106994141370981130044981282) (lf 112155421147208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 8707754990291166740488) (lf 1024123) (lf 1024123))) (node (node (lf 95119232770189) (lf 1135012667535679552) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 9298239971626505338924) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 9371954913417183887446) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 127552744914956) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 108861181181966) (lf 1335431)) (node (lf 131403384938639) (lf 138546787188803) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 7896026214343152943150) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117024664621465768) (lf 1130494775062216712) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3309935) (lf 12349390886) (lf 13624254603)) (node (lf 65424633258007) (lf 1117024659922944112) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 9298023803242437673012) (lf 65426781003847) (lf 65426781003847)) (node (lf 1974385) (lf 138004280049768) (lf 1974385) (lf 1974385))) (node (node (lf 153937533648904) (lf 963864884028997667) (lf 118761215164496) (lf 153937533648904)) (node (lf 8389107757) (lf 9298023796645367906344) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 1144014369366589494) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 7674485120582419595272) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 2751782949) (lf 1135014320561684532) (lf 2751782949) (lf 2751782949)) (node (lf 57729259987013) (lf 8855256905078282829868) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1117024657037197384) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 6124958620587021942796) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 925743) (lf 1135019267223158860) (lf 925743) (lf 925743)) (node (lf 62127843418185) (lf 95662746697774) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792429645) (lf 138001058463756) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 918828891447050372) (lf 3391869) (lf 1044942878038360132) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 1144052852273938499) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 963869282075787316) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587536) (lf 1130522267014070342) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 417827) (lf 1144008871808360492) (lf 135255768875116) (lf 417827)) (node (lf 12953575607) (lf 963862685006020648) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 105558351347776) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968363734) (lf 8707538817509052563464) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 101716168319113) (lf 1080963973643788342) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 1008900880974020652) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 8855446073854818779212) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 8707601870102859120652) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 1107986673470193686) (lf 2617368583)) (node (lf 16308936883) (lf 138546787237955) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1135002771931119662) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1130512367651176462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570224147) (lf 878296496611885096) (lf 16376070260) (lf 5570224147)) (node (lf 1116998273120780468) (lf 783718698971414568) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120901719) (lf 9298239976024551850036) (lf 8120901719) (lf 8120901719)) (node (lf 68727597867109) (lf 1130534362850115672) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 125906229469349) (lf 1008913530592428078) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9372026945722454507560) (lf 581699) (lf 581699)) (node (lf 123710025179345) (lf 1135012667535769664) (lf 123710025179345) (lf 123710025179345)) (node (lf 136905775456441) (lf 972878683709308936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15772000427) (lf 963875884313002048) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 1135001672419491884) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1117015860944044110) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8560181039900245147660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3162467) (lf 91270471270436) (lf 73735)) (node (lf 103916265447573) (lf 1144031964036055126) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564237461) (lf 9372080992216517935150) (lf 14564237461) (lf 14564237461)) (node (lf 61029808201775) (lf 1130533258909286422) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5838659603) (lf 1144021519011135528) (lf 134153572876356) (lf 5838659603)) (node (lf 1564851) (lf 9297969753449839362088) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 1080963973643829302) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 16846340214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 6715425585324827770924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1117004865827602504) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 8707800026287440527368) (lf 2089211) (lf 2089211))) (node (node (lf 130303739076749) (lf 112155286896707) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9372080991117006307372) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487820840) (lf 9298276023513268551766) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 9002677718788222386190) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 118756785979406) (lf 1597579)) (node (lf 1071952929991475342) (lf 139651063988296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 9297978763947629002798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820592747806859) (lf 3277173) (lf 107763280150566) (lf 909820592747806859)) (node (lf 11437512780695877238806) (lf 1135039055815114819) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103366625961301253300994070) (lf 1008905279020531764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913489) (lf 2056376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 156136825651220) (lf 1008900880973979692) (lf 130855843250256) (lf 156136825651220)) (node (lf 16980123837) (lf 963862685005971496) (lf 16980123837) (lf 16980123837)) (node (lf 761933) (lf 9298122883533751631926) (lf 761933) (lf 761933)) (node (lf 140204444672215) (lf 78074452492296) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7046766631) (lf 864791194952532022) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 864785691287486508) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 1144050653250650184) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443547838) (lf 7969633027961332547596) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 8560181044298291658772) (lf 13221568645)) (node (lf 7583834157) (lf 1144026463994478659) (lf 7583834157) (lf 7583834157)) (node (lf 7583965261) (lf 1116988373153153070) (lf 7583965261) (lf 7583965261)) (node (lf 132507057873101) (lf 1130522263121756172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3539325) (lf 1107994372333289542) (lf 1171471)) (node (lf 9076653868811560468630) (lf 7084324435803647606824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1135006070466002996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1990771) (lf 1130537660177088582) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 878300895061114926) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 1144006672785195048) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 1116998268757803072) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 7305649318299359805448) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 828755251310133384) (lf 1135007172595253302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485861384) (lf 1144008871808401452) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986815079) (lf 9150666036628746534988) (lf 7986815079) (lf 7986815079)) (node (lf 3358987) (lf 7969741114352389636108) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 107762206408726) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 139651063988302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 9150548926545760272430) (lf 1728659) (lf 1728659)) (node (lf 9298240007368016167084) (lf 1130537656418992142) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 878307491728326696) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 516157) (lf 8855220874082240544808) (lf 516157) (lf 516157)) (node (lf 8120901705) (lf 9372080995515052818484) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316468) (lf 1130533264412213352) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 125906229436549) (lf 1116988376039227438) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 9298122889031309770816) (lf 15101305049) (lf 15101305049)) (node (lf 136905641107641) (lf 7305793433487435923464) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1417261) (lf 1008911876090257472) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 9150548925446248644652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1135039055815114830) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8560226075896518934540) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 8560172045895129923620) (lf 4899282953)) (node (lf 134702591025301) (lf 1080987063388209219) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443285653) (lf 7896026217641687826484) (lf 16443285653) (lf 16443285653)) (node (lf 132507192090799) (lf 138001058676774) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145171) (lf 878300894926897196) (lf 8781587036667273412678) (lf 118209782145171)) (node (lf 2056371) (lf 7527091329569755938856) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 918834384776822838) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 127005338443943) (lf 963869287243235380) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848834) (lf 810742496161595436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 131948912164936) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 8560262102494514708488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1062952877763674252) (lf 117658683621448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 7527082325669036064814) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205353373736) (lf 9298240000213807661152) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 90169483231246) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e38a88790fd5121e243850109154aee01d8082a57315cc34752b78a1a142425f52b58072020a959c2f304354ac601c8084a5570d7402292aa84df09dc1378302a55f186c31d438f8baa0d7c1c752ad86ae0a64936928925074a0c41552ab88020dca1ffc3ff07e2144a954c5a90c1d12de25b8512a54f12d408352a5840a031a951c0410169229638b858c90f3202c4524823916621e42b74191827606423d6c7ad10454a862ea929f8b52185294ec61f0cc14a6e1568190a5330d54015836aa52f187c34752958d5617443475293891a4a461498106a51f076c181528d805649da945c1330b9a0a640bb52898266173c0bb51f18bae47c2943c3570b9612441c15285903a20a2941c8670fd149f6415927d0be94a062c18694895f12bc2558512a4ff49ec2fd527d90ce222293dd217110549e61058174a4ef0d542cf836a898f1ce4343858c898b131428384c6a39f01cc8e7527588b6130a939c6c50b661632938c041247549be14c9264a4db172c24d8382857b018c04442bb85760bdc15e526b8b4e1d6c30a52698b4e1d7430a526582664992933c79f0d290e3e259838ea4cb170c02d8176a4c71b143a9873c87130d7c1c45261837a022a1c6c06d07190a460aa80ef051b0a44178828ca36301cc8d8525f89620e2292ec72108f5496e09c804302c1496606c80f0a4af0bd417787a0a4ab17042fd52538b6e05a2237c46f0a25494604a80b2a49f1b1437e524d8b661bf2925c2a9054a0c0a924c0ab1fc1491e19f82b4a0df10cc223843f1b490526098802f03da052239fc0f920dd1cee39d857d0e7d491609d81938bc2064a8e2c3392389490e06381d5012a0802404c2ed10322022920c29d118e1ff645687fca47f07ec10181d5016948f639c87370566130291dc095016948e622e86ce913b22cc44e5237827a07540125235840a1a3a919c0170b1948c62e7838186ae0e02917c35700be0e0a44fc895113d48b61298302a45704ec2ee858ca453036c0784f0981a2034c78452278bf205d4912c6931105488e1db839d1c3948860e9821aa43f10c46bf521d8b1a1de43648512916f1744308414d826246a40a647b3916e1ecc90dc86b0a9d22ae45d874b0f6b1ed4455436986aa0da290cc7d9242f22c4413521582620522909c0630109484634781d30605483e2ca83ad0bf5483637c8788817b151c1a487a0817302e400580bca4171ddc2a187330f3d482619e87770e2e1e7a903c6f50dc61632902c7710e0a1e42901c3170c721e021f3c87110e620521f0c3e109de0f9a900c777067a1e823c5c52d0f1547fe2178667223d47f63ba87890f161b142d6858c811b04e401e85b504fa06dc0b3408b811a002404547a988c6008c00a84c30982177c1c647a7800e1ea43d351fb8c4a0f421c8c071072147e63bb87170f3e141c36751f78aa21e5c8fad14910d147ce43687c9915a1f221c8c35f097a177c1c851f182760aac0d98190a3df1a842de85fca3db165c0a4447b86861e72236c46d08f6144a8f5c25b060547a6294840aa3cf094c15b51e59162220a3d1c7770f450e2e1af838aa3c70d7409c804b0049228622d85128f5b1eb445051e18fb622128efc5b700960dca8eec86710451f6e45987da871712cc1c547e38baa47623d8c7b10fc5476e1af838aa3b30d7c1c651d78bb6178c10e51cf86be473a8eac1510049474e290851b17d1453e2d88660908f453c42351d18eee064c2ee85e10f45473e2f1838ca39b17840c851cb8276064a420c841118621a28e4c6cb0e79471e2c186fca38b074c11051c38a52120a8e0c35f072146fe8d68550a37b0d7c2f18390a37704ec2f18192a3730c741a951b788b61222451c8c31081223e451888ea36b46d46ff865317d146d6327865b17c946ce3ba878a903b22cc40e51b18bc60642427c8c3109d46be3e7886a8f6f1edc42351ada29621aa42bc87310ad46ae3da8852a353208c43387e0a34f0c748bf51a58fee22b43e8479d8eee1e728d1c81d116622128d0c32f066a308a8a1c56f2286222a8cfc6d906261dfa8cec61f0cbd466e3fb88ad1175230646088c30fe546661f58512a32f074c10e51958ba6183a8c9c1d30cb2054c0fd46198ae21ce230bc6170ae218628c8c57d0b061a2a8c7c5710ae61a2a8c6c1f9060605041258266a3171ee445e5189814218ac8bf51878bb21ce28aec31522b946168a488b4a3071dc429d86670f2145d61889174a30304f409f8302a2ff074c0ff517d849208f45dc517b879e144a8bcc2f3043945de3ba83250cb61e3243bc76f10ed45d63b785210db21dfa8b9d155069945c640787cf91721f3a8b7c32103a6053c8b683fb03f545b60a7916b864207e28b4c30d06122ef28b3c80f0feb22e43fa516586c20d8c289516387da144a8b0c26d22b1457e07286d10909457629086330f01456e129915983a60c8418151578a42047a8aad14b101d1ef63de884f0941454e196832b18214546126829c90ef14843bf48178fb21a4e45887e48d231a442bd86928f771eec40b47a58f4a21dc2b7514f913223223f8c8990fe11fbe46187eea29b116c242514b917222da8a4c8c31181451e0e99145864207ea8a1c8b110ed450646088c310191ee63dc87d48f831f3c45c87c0a27f029c0548bc8a27b10bc89dc5330aa1155628d830b023d154e2aa84eb0aa5) (ReplayFast.packedGroup 6 0x9ec07852db8b7a1a7c20892daa6ff16a444041af809606ba440c04511014d0e1f19279907a21220d7c1af268517262e49278a6fb0104059537b837216ac9bcc27b02cd4dde03887e2a6eb168c1b453738baa0e329b8c3cd0c514dbe12982b8a6db158c229536b8ec2185a9b4c5e3031d4d9e9718084a6cb1aa41ce85f8a6c7015c40b9306a6c312342b184e8a5b74b6c1c0402f805e079c90a535f807a06ec15e535d80ca02129adc5b502cd478601b83970296478492a53598ae247629abc32122fd4d562d58164a6a71f6c44285f8a6a320943d8814aa69f06f4044534d80be173c93c534b80c24ac29a4c49307360e0a9a3c03d01094d162d1921523524b629a1c5d70b5606440c78167252605929a0c5b702cd4cfe17c81fea67b019495a533b8b6e059299cc0670fc54cde01e8082a66b00dc96c440f8b8606840ba44098812140c20752918d264a94944801b25214cce2e7805f041610448ae52a58b9e017c34992a502e94cc632986b6a65f085c2ee91ca9187085c461447386820ae2232c4650d96038a235c47308d511f602e847ca65b3ffc0669086a6570cdc1a953298a9e201443553278bc2063a992c1db0b194c8e8d18566a64322142fa527da4fa0e0298fc57b0cb9467e2ec919ea63b1bcc240531b8ba216943558610a63315042b2531786860c0a98ac5270f094c4e2c886a324f94c462d7865ca61f176c8e044038806144a986c0ed01c54c2e0958d3ea61303e41c15307841205d2982c2ef057d4c0e01f93018b520dca97fc25305114be62e987570c294bce01f92d580ce021201ac03524ed4b060da8065010d41e62e98751258117fe83c819f20e117f694283828acf17fc2b385fca58f220c2fa52ad80ce476a45cc067117149ce2a38128a0ff0f3c04f475b8eb6122283ed07f21060ea483e526d812e0fc48fd523da406165401a9227910a207496c520d8b820e02902c0570412170c0ba52038b2a17e28f6d283251141fe1ce839320fd45768ae9230a3a316bc1b9519fa3221cda8aec82d0fd605d2461c5dd031d22e62ea91c0898f176426348b18bc248f2456c04125e522662e19226912b04ec8e8488186ba4be243fc3a125a921f634e92c690f70d74939487380be4ab2438c35724d9219e09891ec90cb1dbc90148638eea4832430c53924091e0e3b78782828f04c40a34145826205120a5c13102950d9e1aa836686db0d541b64179826605e20b9c13302e50e0e1ab838282eb04cc0ba47938ee21e4a3ccc7710f311e563b887948f231dc43c8485d8ede457240cc76f233d1dfe3b7877e870b0d5c1c247818ede1e023cbc7710f2d0dae1d6836a8fff20643ff47d790321f5a3e5c8190f95201e4398806906b21cc438480b90e620d20e8c80b03a11ebe40587ae800f219c003482b90ce20aa41ec899107920ce44c88328f8722643e147f7915a1fda402c8b910091eae45c87aa907722e441d4837918620da049c8c301251fee46187fa8fdb22543f648039162200a1e5c8b1079515be440856e90b721fc2b7484d90fa15ba425c87b0add13f643284fc9093218427e483790b613f2403c86309f9201642e84fc88b3213422c4803909211623f6c84b08b10f2e41b83ca85db201c17647bf900a0bb23d5c80305d907463f681d081271efc04940078f56001a3d7c7af000d4bf62ed8388a57b016495e52fb80c64ad2944c05f25110e361af838ca4a704e492952398ef248e20a4c59d029148c602f9230a4af14fc92b51fb86c247ea3c5c7750f150e2e038838a8d9f1de436741dd827a07723cdc7770f351e7e3bb879e8f431ddc3d0418f8276063a0c6c13b03190f461b083d082d304e40b441678272059a0b1c13902c5059609c8164831704ec0c546298ef618a23c4c7750f111e1e3ba87868f0b1dd43c2425f827e097a0b0c13902c11e363ba878c90ef0c6443b437386ba0dca159c06f056547c603791f0a4170d0c90540bd8eee02f28ddc0732375477e1ae91dea2ef14b48bb52f987ee0dca968c2fd05f20ada93fc0250afe063a1bfc5c106ae49fc1bf51cd88b612fa101c1b125a105de2e18133239a05da0fec1fd05e6080a97bc6990be94bd603391d886d700d41b552f381e2006c0595227833e489a978c06725df176c8ec51e58c3e19723f2c5c10fca479492a52ab8b5e4aaa949c33f22b51f563ea82ed10e6201a413c06503624a6a3f5c80b0fd51f9609983570fca209c0bb929307054bb601d9212a5d70f3c20552e985460c0a973c06101094b9604192e38016031a913c13304161a8491352e1a44a17e296fc03f05794b762ec861f0b19473691285fa856704ec15991cca5b749ec2fc52d382760ab42f0818ca53704ec94d525f8bbe497a1b5c3550b2a0daa23ec35725a511be23e846ea5b30d541b552d7826605da0c9c06f02760acc0c952d58b261d2492a52d182764b42969c493070549e60999278a36304ec15691b090bf1274429c4fd10a622b442f52d1855646c2967c06d23814b362ca85bd0d4217e294dc5e1253546f603991bc896f12ec25b52cb8fd615bc4058880871f01c41c7446b88d6144a8fbc529090922ce29a91f6911b22cc44652c98b3e1b7a963c1eb0b360f6c95752c5807e0212400c8c310020bb2961c5d525514b063628736a57f065404552bd8b8e10541c048798076021238ac13b2361)) (q (ReplayFast.packedGroup 6 0x4ad29bac03726e94ea602f93a8a51b0ebc9465433862e50ca902c19f2409497e1af925e90e30174438467b882a1a742e3820d0c3619ea0fbc5b103ed4cee025933aa8a30c7ca2853ab83764eaa929c04b24a54b7619e920125ba1e7aa8bc3470d1205fc8cb55158a2e10ec2a854a18a3e5282a89c51b062213742a791af292506060c0806103854fd618c85210f9e452c08f93f510ed491e0bd9246a7a714e49e955118a7e0d0c3cf550f8a4a11242b254ed8a3e53b2a86c5350a9d542ea84858d0ef2095c8ac550982fe1a0c8cb55078a62541628d854eaa071a1405e55019c7e144a8bcd17906a553fe2a791f50f294ec619f93b0a743151c9d054fd8dda1e1aa7dc2fd05e2053c0fd53e186424f8414454f986420b440a793e127f153de2908120a9eb194c0ff54f3815234d2a78c06b248953be32d878aa9db02a409054eb868e1a143ce48a58e3a2292a74c3490a8e02f43cf8681114949ce1a4927283ef010c0fb816887fb0fbc1fe8512a44f16b4a5c42a18b8200ac2ca82a124aa135c2fe92d8854300ac913429f85420b9414f440f80a6103a97bc81d2731400e2c892f69e1f3c3c0d4819d20053c3e787819f1e35361e26f84dd09ae361a570cae104662c52a73c5db0d1553962df87450bf5538e131814aa5b7017c96d52e1a5c205d2a70c7290b1946a62d191a8a9bf168c01b94dea2bb017c8ae51a9806e46a2a6fd27704c64d4291ac5cf00be1a4c91a8174a9bb00dc2d19214a9b7194c05a5233803248ca8d4c369235248528aec5cf22b9536632e80b10cbd4c26349921726124a228dfd1bf0f01535e1fa91dea9ab010ca6a52c98e660afa3d6c7ad259153562d881f702c94a7e2e9929ea9a71764347536b8d624daaa68c8172429533e01c80b4a99b16440d085f8a997148418c8780a6d301cc9b454c98a421e02a63c7d7117e1e02a62c5a50c25530e01b85a3298600baa58c5af007e52c2a61d1a906d14a5630f9294a38f471c32f54c1902e05d294ec5af253952fe02f8898a71f06949c754bd8092496294ec3f5253952ee02a8382a973187c91554b78b7e1d1c2fd54b582b207e2a59c5af29630fd41b954af8dd61e22a56c5a50d62183aa55c7610c2952a62eb8614829b05341b454a781522ec2a52c6af089d224644891dd06d1225e4158896a947175c0c748638a560c8c43154a1815a0482325c63f0c961632a4fc36306be1302a4ec5af0b5a1202a4dc5450e4e041426154998ffa2042a4bc77b292b189428954938a364f92a48c0fd02060092a47c5350ee2146c402548d88b61322a45c1d9044152261ae83610809521e28b942aa90b192431e858c8dcb1b9437b858ca90714d49e691f50a9d52063db8854a8ff193c206547d8a3651c29e6c333279951ee28d9471235e153aa3cc4310a6651de28d947128eb46bc2a854738a1a14242615471862a029c090546f88a61022a36d0e51eea0e6487d529d8d5a4a72a35c39307563d4aa34c1e904d5519e0c082baa8cb16d40b454638e3e088e2a1879e843f088c17c821ea8c3193c202545f82f60aeaa2ec68528a9516e0bd9459a5a20872a2bc53f28ab0d1c3d054538e0e3382a28c5272365513e2f0818ca89b118c071544b863e46caa24c06b0315511e2a19200a88b0c3c0a1826aa7eb03949fa54438a3a1e02a20c17d030a0b62a1fc705287b22ac43b543b8b62058aa1cc7210f3d50dea19918b024550d63348792a79b14d49e654338c7214743c148658a3a2192133c2e903c2099aa18c68524b950be1728268a85b18340e3542b87860f8aa14c6ed0f11509e3328796a84b06149235423800e216aa10c72b0e62507e32686410b194fee29c93faa83b0cbc3ca53fd8a764ff2a0dc8570941501629383250a7e0d0c8d9879f0f421914a0253ed864a4fb2a0cc3650901505e3348796a82b094c14554118dd650423a6c5e70e99504e0c082b4a8230c94a07c5270f1150360b5829aa3370c4c8cd877ea7db149c9f6540b8b660dcaa04c5dd0319501e3428347043a01ac11054058bb247f2a01d1490f2d4f6e0a093daa803117c07153ff8f7622ba9fec6670f2d4fee3828794a7f3053c14453f788b613029fac6d105154fce0b6829aa7e30f0c20d53ef81ca0a329f6c65123654fae0db9336a7d3177c1c453e78cf21e5a9f2c0eb023d466e8cd8268a7c71e5c423841aa7c30bf40fd53df88b612029eec2f903f54f6e05081fca7b314ec9e753d7a3be3f3a9eac339044111a62348512a7a71c4c3ca53d181f20a729e7c333279b1c1c3ca53cb849a20029e4d3c107bd4f1e9e08122a78b463c2e88612a7874ee408853c1907a1f4a42bc85711954efe37f8794a77b16d40b153bb87a2144a9dcc7cf0f8d4ede2428481276b01248e853a3808e4e8a9d9c04702c14ec60bd821aa75f16ac0b153ad80e2476a017c5a3005d4eae2d5803d02c94ea62e78174a74f036c12f53a58e86159a997c06b265d4e8e06e80f0a7430d243cf539f8a7e1e7a9cec06d25dd4e6e3578612a50b16dc44048c380d6230a918d28524614dee023937aa733168c99a539786061b1c12f5395831e4a4c0c8539380de0aac0c85391808e16d41428166a71f165c017538d812e47ea9c5c80f06994e262b981dd06054e1e31381dca70b165c2de86a126a600ba254c4ad0952144a9c1c3e90a25458e1fc9162a703) (q (ReplayFast.packedGroup 6 0x3645a0828f0e12135c368943cacab148418c82fd2b8307ecae081f8915f0c8409c815904da09ec04187cb2caa08bc4ab807b1c5a22bab2ac08311de594e457964d91de143cb2580e3004a02547169401819e3932457c303280248da3e5c13901e60494b26895715ba3064633807b1c5a0c0c0ea949118b61c2426b81170f8a1f2c3fd88af053e067c3a7565183e20c0ab26c22f01e604e44778b4d160a592c18181d503de52445a0870909ae5934b27c0cf01963e8ab26c1170f8a1fec14f82091e3d592e71696498196398aa6dd4db03f1591e45a914927a55916b15812cac8708dc1178b4aab8318acae056418c061632b1fd5f7053958f62e987a2ac0301ecb008f4eac771784035818eac4f174c39c5617866a4fea6eac6791ba94f0e18c93c322ad570e18c95692316570a139c273060557de3fd87ccab731ee4a7b52e580c24b92abbc063020d359618c95b8951358846b29627069e58ec0e996211aca589c16682c1059e380c6938b4f151a2a2419082471bfe585cb168e07043a47146ec83330e0e14ec0b587152aee1e5446387fd053e57dc14d80f31bda092c2a283030a1e1322a5ad4b5010558eeb108d652c4e0b345a7822f18d158e619c8352ac6f175c10e53e182b64f82b1ac061025158ce0068106ac630194993562f80ca0642a5ad2b5296958b6a8f867f0d0658a4a66562b86420d4ab14c7792b0d589eb108d650642589619d8352ac47004c05a5245838e07040329244a8270404a095621869604b2b0fd3fd1bb157a61a395e8ac3b14e4a0b561b89960462b0cc34522b1547e326951eac2f0d1434295db2afd58560798128ac2703046ec56118e4e041415c560f80fa364ab06c51d07b21e02b05c70d0e224b1e3d292c6ac1300240c5560781163d72a27d44f2376062c03784c4ac0b01ecb01c07d164158067a2819b1f1157fe03d8f5ca6e3094cada92930ef24dc2afec33f03a60c840a782c302f607ec8cb86ab038157ee195834cabf3455c43b958581ca5612afbc0f90e260a7a44ac54706922252afac2fd051d57ce186877eabe353b4a388bc4abdf113435c55258a762f42a1ac7072869083e1078792a6e3094c949833f0ef6549231fc63f26e157b60a781fcabd750ac6ed55e98d121a1cac355e78de653e2af2c65303f953a605e867d29d1578e2148dd4abc316c414755df887e36b2aeed16523f9576e1a38689043a1784aa755978142080244ac8952b2e553aaecc64f0f15575e32981faabab0c2ca7655d3a88636e29f3c53b27cd57465a68b0527b22ce2ae7d4ed1b71530602d94c0a80f0d140e98685280e553c94d9196ab9b550446655cb8a02143420655c98c1a1ad2ae3c13f2b1557160e983470d0a53acabf85e1232d570e5a594431659570605095bf8f02462ca7b55bda2961f3c29094f70f0202843159356ab77194c93855b9a2961f3c190852127ea53dc3c095af85fa0284ad755b78ef6075c18155b58642056c3788288ab67018404355b1aa4e2db2ad7c62b03fd224ea968b6c8c3b10b41bb841885d307240fd41d18c3a0744449863a841f0ba4107829aab5b09548ac55ab8a420c64ad3811eab1f0314ac752fba5f604a2ad4c06b018d569e8c58876ab4b02fc93955a3a9da340aad0d4ed18911eb636087450f59567e0ad8200ab3b031c939559b907a50aa055c51d0c7202aaaccc61f03f522560c9889500d649ca95cc5712571565e997889500de04a2acac0f90229564e05094f6a64b0bf41799324ab230bf41798288ab1f030c012417d818a05f4112425784ae1b3a3d6c7ad0069563648e89210b1929f653e8a810b19562e12a8024ab131a1c34483470eee561e19091592302095c2c64c2b974e08ac61554c7862e1484a63952cab0b1b4414755838f92045aaa3c7312a8d5606121823d158d55fe10e9575044155f61e683cf03b94c968c09325060555ee119823d16d955e668780c1183155de035929aaaeb01ac0c85573829e070aab8cc2b045e2c42ab7c257060555b62ba85710e79548ea91828eaad70c0c8c081d70b1955a6a768b2caacf0754063524380c2490aab2c01b020d558e121823315b95586364858caabf01940c5555d80c249caaadc1d3064245840fc555981320772aabd3a129a602f2aaac32103f6554e1368302aaa31994aa7c5470f35553636f889f1099552e344858caa93090c1248b4aaa8f1cac2c640ab815650ae214942aaa8b075c9b85543865645caaa0c7bb069954fe43b80e50da2121aa9ec7cf29d954ee3439370aa731c849d055378d0a1ad2a9ac341060554ce190814f29f60a3aa98c50d0809510e3189442aa5f055c0e3552d8a4251c2a95d4cd0d6954a60a79146aa4f2174290918b28e154962c68725030e0adaa91c2fd0401548603d81168e4b1c6c392858c88e7094c239551f8642056ca8ec1d303f5533633f86830b1922ce3b888b2a2f30ce48bc42a1872e0a8296dc39d25b50c3e2e194cc84cf0c3c13351e18b4647829b2c5c126c9505e19a9416a00716f480154e58b265392a71c5a129c5521e2129486a8ff14b4a3f54ab8b5252aa9f2c31127c94fe619093f8a70b06949c2534980ba4d229a2c03726894c1e02b930690070d6c40147ed86b61fb222cc35b08b1074609a81d087970d641e5551b862a52829e9c33327a553f619194fca9ef0c64a7b551980ce) (ReplayFast.packedGroup 6 0x246b32834f059e0b341a89423040a0624b5086972a06478c3b7952502be038c8e98b9517d62f9c125831906661b5c5e8853b279e23143e7914b0f5644e4a7b8781012207428f1cbe904762d3a071d42303125a84a81815f123a2484071415f84765742071d42303125a84a8195250da2474c5ca8beb17ce2b1cb4c831906661c1cb5181d902be522c07186650f262f44462853b0f9e452ca7b95f12bf21e0406880c90a524cec31593e3078210320afc00d001203bc147815f23c600f42438f910e764a6c25a95b881c7522cb5c8083004a3e44076845f01c603f439d56b9818a087c0328f0b01923c7ab51d56f060638b477b8827230e0872a92d52504765a8aa12c10128495ade2d6865ead6b08ec58856518c025942b59d5cd0f2d5ac609e813b043905fe0bf821ead5f19943c856ad8e261e62947c77b251d5aae08080fb00495aa6b4f806f04355996b32812cacf30ce4b3c5665863658e4a1155d196a25744b32952cad4f38141998d24aa4b06245f48beb17ce2e5443b88b5229254949e7556f8ef255bab52c04100860a32b51d661169d5a86b508ac704822d2ab50c23b048e2f92b4fd69f0441522e92880b300260764a45969f843617740c8569d864650a2450c52911414e1e05380a91789026604c9386ad374ad401c801301655a6603d8ac68f1714b43c586432ae15a5e05f9614ad2b03ccad25693885a3df2b48c8af01095a3e3e79470a847508c0c4812d059a5952b46c70927a1215e42b849cad17118c289568982d60ad2b43c7c9022958461a09610945328a45168024ad0b08ac6345439868650e2abdc341056d504e1a09412aa6b094ca9a4c2baaf630aab3ac1c1038e01948e5555f820a557aa11d675025905be0b8816f28455a0e1158be8ad0301ec08c420f866245243fd820f100159fe271914cacfb4ff45e8567b89aa2edab3cc31b06a559de2a28128aceb0c6cb12567380f60442b38c5371146213c20d84f9094156c663495b118c945568aa8876a6eb0f549ba566f8a521012b36c07d176d59ae2a28105025159a619883351a51599e2f08738accb1ee44655663846e08ac5f25661ab4e54b2b2fc33d06a559663eb9658912731a4ad38892acb7029c5f4463f8cfa18fab2bc50f0a0a120ab2ad655045608bc563565595ba08ec5b656538a8e4592b1ec5d12c7959462f08764ac8b45c41a65549a77204626b1d5491622091c6b15623a56a00e4b11562d8a764f8a443c88f110d58ae0308065043555c63ba93a1017a151c2ec95dcaac7558cab85629859a58929eed3dd06a5580e198943484db0c841369650abd315fc2c2868a8313218c0c454b58a8a040c094418b8026062a9cac0a902394586117824718c944e618c94ec951306a40ce909491db0c648ab4189825a0cec0c448b78a86515239fc5e10ed50626096873f116e58ac166913905820b3c0e98a8911da06242eb94b522c201ec7168f8922b206941368f4491db074c9c99575032255fc094801911da4e5428595c38c3e5552ab3cd250e0a3462a03c5e12afd4e56b14922aa2c3559c5a8513983a61ddcaed9293272a55d40379272951f0e5c7b448ed8012004c190815b03f607e432c80b4916f0c8445b82cd06a522de39f81d3043603148cb8a892c560b3c16094b5116e23b4a038a8e91db465c8b0913916a122de8cb88b711da458603d965f1c5a4582476c8ef11da58b245bc78f231e22dcab395c180f656f67a7819f1f11559eae888c5063256f2a5ac3212969557e12982b4a2731ddc0e9832111de57a4ae1815b0cb207ea547ca93151e58b239fd6450e7e04b416682cf05825024969955f112a44e456e8c1918ce31ac383807b1f2144e689c822f16a144e61178b4d160a2ce438386792271557603e8fb189be045a39fc73f025922be031955c8f970c64afc473fac8a2a2445782c1059e0b347d896531f62559c03d8009045e1cfcb2f832102b61f2cadcc07b1e9e3ce40cf82991f124be47c8473f98ce018c030812924e615146358c5b0e761c1c39f4fb195ba2c14ab395c11f62580c19095b715ba38b418181c92c860c6456e83310ede596c7a781252caa3ce4326829503fa0bb405095b89f632b74ae083210012559c18c8b0506621dbc0ad827b0f96595c06794f70f9a598418181c903de20047e182951f61598673d81091cdd595eadb965595ba3ce47a780f904160a645a08f8d1f22176491987290d2957065828b4d00c6018409492730a8a2ce45a8873b01821c1c81355678a420c6419082fd04da5702457d64515120b0416782cd115e559cb2a807b045e091c63296572cbf3d3c0cb8f44acaf148418c832125764ad414781fd0da218ac329878323165682b2ac8af06425952b29c22f1831592e0fc80a103f656fe31595bb86321484adf5567915e0c8456e8b4d160a592cb2a96572ace002c077828f0da256745a887072b7650f4086964d82163cc2addc70720563ce4087943caacf0c84b2a8add11da23bcb21965301f22d042a281292ace5934181944d246d559e190956703f656ec0fc565391da23bc190965301ca580c9e156578a420c6419092bb256a0a3c0fe86d10c561e0c45e87b92ad2194cb21564b960a0c8409296550116592c18181d52cae03bc14786d12cb6033cb2ed5a729ed596e78f82091e9d596645f8782acaf23b447780252922)))) (q (q (ReplayFast.packedGroup 6 0x5a1c1158add180a568416387d101d630643fb824d2b615a9e3689468ad0f59ec0e847bf8fee1efab41c22b04823192b3dc31f2c4959a6b348c19066631aab36cd2301d60934b2dc7d502355956126831f01d6046c3e8961b8fee56c2b0ac31f2c0b0cec1638352ab6351a43688268a8d314ac3c4540d8a56512a9dfd3bf27614f46368967ea77f0bf49234215ad0e1f420e8c1d10259078e22f845d04bd026610a809883a307440f1965b277e349c9e8809119a209341888be901d6046c3e687d10fee0994b418c692a06381c3b881e5866607929e8cbe9048237fa9dfc2c72cb6024466880eb1f8e22b481a489384ca07960f0880083c707440f193bf03ca54b43e887f7014e595404888930456319c60286d901d651a29dfc1e303a259549df88938676224a9dfc1d103c60794a9c965506764efc306835305e258441158c6b18b614e4a9687cd2292531cb30862b0da25a9c35a53bf83a2078c0f2822b2b610796b2a81e501222e0c5f392d1adda53aa922c17b25a21d94a2f489386a60bc417992470ecb04949d841e581222e0c19d835305e253acb0880eb0fa22f6c3e4967b2cda04620f1c1d12caa078c0f28893172a2db4198833b0eca02445c1824d29d61f348a487fb277e4e84a3186ff27a22f6a3b2c09117062e5412683110c1a53ac07587d10fee09a413286d1028249143b24893ac0a07960f180912d92078c0f2822b1831079612681e503c65954b6595b10c1a586a0f2c89303c759540f18b952c0a02445c1824d06220ceca7580eb0f9a1f448a487fb0f921fdc13482650da205040f293bf28c62f6c07c967b02294efe5f583332c290796a81860d17d61d940e083330dfe50320f1d655012207949df8c810122078ca8182411999078e0488cd32dea32e429d81e2852f01f408941e38c1a54b43e887c90f9a0c5c3b794c706664524048862b03c61ad44008c9f0cca01f43cc86ff052e1dac2658116a77f0794b2a833b277e151ca8192090f3e02f438e86870482348c126961b0c16090453e524186661c4c92093d2ad4f1d94b4dc6650dfe1e429dfc1e52caa4efca9687b9062e1dbc1208d231c02093419996d52d33078417653bfaa5a1f443fb87cd2292029c30696991a52343c075961b0a760b94a3486d1277e1d92a34c31728d25962b4cc60d049a586ea9687d10fee1f2418b80eb2daa09a40a086d1038e1db403a961aacab0244b2a96c92caa0b4c1639605112708ac44951c78b5a471ab2ac2d3058e0794b02c091172a2e0c5f3831129d603ac12686d92d8107960f295032dea54b43eb88bf0a4220641208dfc83cb02440f28cd3199e3204a9696dd0f9950966948e05280f093436c917981d609a20f2d52d0fae22fc3e683170ede45d469296a7049a5a620e8c1d122f22d3c2908ac728e21f5c45f87cd01222bc4a038b052d9a0934b6a81e516a2540cb5041e595e22c141268ac70ede0c442908333100207943c0540781222bc429094710fae22fc1649406a2f304b48bc8341169e0d4c17896550a422b1ca3887d7117e02445789407158e509405380912c225a6c5a08b3901162c84b0291db2e0f0ddc780569b95e203ac456969b16822ce4590960523b60ddc7945705866e59ac8e28cc30cca2182b81c1fb2e03010cb7fc5ab02cd5bf612d86e124715bee0c48dfd1bd203ac9f284d72a915be629096c71bf95bde07593c2a30b45d48c293faadeb02445c1952719995bce2d581fcade303ac08d56ef8c561022b76c7d7117e45d2449cc670db2224a8dcc33723715bae2908c672d8f5aec8ba5179a2f204b2a03d175169945e6a038b4f2d8e0bcc18282ef063a5b34b508ac72a5a1f343b78b0501222bc4126917916a20cccb4cc80103c25b52a03d40702591bbe37786e12a9553ae29093e4a80f5b1c18e96eb012208ecb4c5179a9d61a14a039178add7024411d8b82aaeb175caba56e98dde1db2b70d3e50f9a1f443eb88010fee22fc0e496e0adcf203cafd5189863214843e7914b23115b9612688c5118e1fd43fe87b504d20a74085874aadc74f943e887d70fee22fcb70c2650f02050431581faa88744e48c59442adbf15c437e56dda2924f6465c56db863214843e688b5231353dc8c48780adb31b6486b56d186664ff2b4cd6992da15b5618996d52a595b5e0259340adab03acb69c7d10fee0992b68c0eb1eba40d495d96cf8076005407856cd81222bc45638add169e2c1412696cb83960c5ca9683310ede1f52b64cc0504562e0ab63d62502595b160e48800ad87093429080eb27ca5b068d28268ad7f0054ace56bd990221dc29096bb917a1ee49f256b9801a005404156b5849a466e290919aad471bbc2c656598a420c64b2c94f6acfb07fc0fd964380864d6a8b0d64322c22b72b32c01d001e02d2b19c36306ba1202b0ad67d17c9559eb0a95671a515856afc8e050e1237baafcc7070e2637aaaf8c32f27f9552e343954aaa4b5494b1980b6abc74524a0e55d1830a4aeaadcc28b008e0a22837d06f2bc636daa92c013001202daa45c73b21b1508e00f801101654fbe19186f90f0d02464318090a53750ac59c51e386e203bc8e14a818a521034286848894972a4c54086671495474eb0a8110974f1b449f7418980f62d2a048c1892cca024416082c303a10246048812c83a356040afd6b5174d038e2c1857b0e79) (q (ReplayFast.packedGroup 6 0x92cb43831109ea573cb7895a30e0e028419980eb27ca07e427581410f2a230413244f581ea0734107831d0672074c3ba830327b620246ea824b2d0e13d2133c65104cd13d63e887f70fa620f43e69149063a0c443c9906f2bf2369405480eb09ea0994b0dc62b02825472afcc3330a765b443ca87071bf913d61998da51bae147c38383e309ea1e523c9c7d10fee1f4c41e83111a0602a4075826502825474315961a84cf14ac8d9420f863a0ce40488793041e334465683192db644e48a487d7117e5324315917f2a3a5a1c0a88cb9199e48ec9ec97051901083e3c9831d03a607443e696bd229257e41338333049a083c29d87950e0e5ab470155f9abf214ec10741d1862253b40e88dbaad8f14e429d8dca8f2702443c98cd12d8e5af466756c7863a5b6c8a48cb90a764f64afc8c80a7c75b4465c4793863a1e4cb4d80a122fe194cb6396d52d7a581413383332d360c4433380c901d64f8ab6ac31103a237fab63c31101d6455c6ec569b86225bc23c9c311063a0ce43e687d122921fdc3c996870ca654740a0820f0a7657e4133961f849a03ac13255f9867205ec16392452d36465a107c20f1bb11e4e188831d2d7a58141338333063a0ce41a996050fae22fc3e6914903be1e4c31594c92c3e46d23c9c52906660c748c9833903a645fca8e80b1027206ac8cb821b0cca049c09295e92322563c263845f292e1a2c2ed84c92bf21e4a133c2671a495af618e96c8ad5b03ac0e75689849a073ab36c307270d59a629c96aca7c714ec08f811b09de03449f155ef8e0a1d2a9e8d15710ee03949e855b1ac8a4f92acdc8870c7552be2b98694a94307fc0eb8694839b0734096524186760b641a941cd839a49045a780f527b64582a1ac2c906a5503629594aea48307345a88add01ea0c74a068b0501222bc412685210ee20cd4188924101e950360e691b98a42024457887f105923ec6b638b4c8fe346e407a41cd81ea07343f8809127b6301411b8ccc98d70f0c214841a8fe303d446681cd03be0c447d887f118d634a46ed8dbd049a03ac06094ed0a3e02a41e184290fa61f443e1883d0fee03541ef826500fa4d123f8c7f127b71944a0647f18d2241bc22887f1223d3ec607a8dd5863a53ba632c151016207f2466c0f510130c74b0247f18fe231943338c508fe319a46ea41cd81ea0c7419d8091039a33446028cd327b63204b438ccf1972024419a83190a421dbc060867927b2231446388c9119a1f3c8a587c90fe253dc3c080a10c5607fc0e488090426327c06782951f614f6e04881cd180a334c6688983130e03d49ed8cb8a84b054405a53db863a0b1c19a83190a420cec060867927ce231446487cf22961fc4a7b8781014218ac0ff81fd03920bf40ea815104265aacb44524181d65b8248ec0f924811ff612c82b8841f1484b638dd683a303ac8ab41cf86221484b7141cd81ea0c74b02966906760d4c169831103a207340e78267123a093410787cd0fe622d4a7691751b76194c075811b27b609920e7ce0318ce375c29093e50f9a45249f341cd83a21dc41889669012250940e68267123a2314463824d0e0e1eac3fe81cea84b319c11b8dfc83a303ac0e8420f8ee21c1c107491dadd631a2133d2d11a4d07461888e07284a46948ab41cd862259a40e696f92dd6148436c88192d7a22eca1a87f7284907367038c691a4e580c6ff40f584ce07440e680f5025a2474490831f017a4e8434486870a5647f207ac0f502594e1e197834c9237193c3c240f58122099c5c181d1039a2b1cb0a8b95063e2fac12683390622247c48d96c917ce1c1c5e8853b29422f94aec9387178a5bc41e1842901e9528629d870706660c443c588c52dca1f3c36893e50a2a1e22a3fc433082d392e31a959b0fa5224e1ae8361284651fa3ccc7cf0235099e133812c8f17199c3c8429b8d8a1ce207ac3330f9a1f4c8a487fb0f861e6414d829d0cca05ac02d80f5043e08742e480bf03921f9c06a809300f21e9a133c0a7062a074418f81cd0122099ca8195d901721e2c5788cad19a65b24b0294a10a3e333c64087cd0fa61c1c1999149107a32e429d942b0f3218ac33295ee8f170c7c05383152de21f443fb878b112603ac17283152b611e2e18a80a72bb25bc43e887f70fa620f4596851f01d61e2c94d4893814e392c18f9605062a029caec96f10fa21fdc3e9883d0f9a03ac05383150f16586c1268892ac37340c6878e018a3e50aa3c5c62b03d21e1c368826a84cf0c540e681d1063e024413382412d4258146668db71a46528412687d101d6586a133c3390eea0c7c8c080a7062a0244296878b0f121b4412096a12c0a33347008d230ee20cccb3680eb04ce5b368d2811aad975b0408d56c986725a1e1698352ad070c7c3c4566b8baa1632b31c6eb0f09577600480c6839b073409655a1868259aa0e6c1d10eea0cec18f9181039a151c05e93a10bb25774ad0966316d9577633e852b2bb9081e18f8352839b074418f833b012256845638b8316da2fac1888771066a0734aec8353178a0b4c16394ed17ce2e543e6824d0e0e1fec40081cf840e0a6a0e6cb6d17d60cd43b8809117060c4448f891b17ca59ec16982c717ce2e54075824d286a1c1c46288c72dca1f3c3d587fd0daa1b6c08d81cd039e0a6c14e80a501ea05baad0c1d1063e5a0caec8091062a) (ReplayFast.packedGroup 6 0x490e90e831d281948a62a29274a43b3fdcb5051b9a77a50ec92d925327662a028c6c31f22af0cdca1a506f863e50327fbc19500f13ec612c84fa9e5f0c343c04a8785361b14b6f4981a962070a466c7190e46507a3f7c5df24391e4e2b894ae8ee7137c08c46db8cf231aa36ac3130f051b1e2be928089f70b2c92344f7864a53ba1f8d5fb29320a7a14ac151253509461928302849f0b2c15b421382a607f20f7c52908a6102a0f1c153038107463049640839f20040a082e8839b07e430f81718b62197207ac09b07a1024e1a487772302024c8d940db803600540634079825a073407a8091063a01e40e980db29de05c45788b39165a0c4428f80a929da1f4c41e942b0c565b820b8c1d3067a0c743bb8809230205c418140db81ea01e40e981cd067a0c743bb80910606073c5a791b924822c145788547067a518c9048b4104be03e407580db01be40aa0e7c33d063a1ddc0e9854701221fc44048f2f03a60c0c04881cf19a23334a218cad03c6464c8ab86c7016248a40b741cf83a60c0c12580910622073c0e8906f0fa61f443eb883d0fee22fcae98dd91b7603ac1e1851f01520994b0d83e2839f073cb4d80a12e0a5c320e7c3110606092c3e887f701d6073c132970d02825baa0b8c79303a6576c05e93a10d0e1b2c2c6825f2326054c00d800d016a07e203cc079039a03d4295831d067a1ddc8c0944b01271914ab8407980f22d3c290876f01222bc41888add039a0cf407a831d0eee05c4582833103de2d3436c9175116a22ec45e87f70f72564c04941ef849a0cf4a3193a116821bfc9f280f92c7d05c60e68079169e14840488af12a723ec203cc1cd01ea233403c416f8a52144c1f8848881270cc412688010392463203cc31d0fe2077c048854700f233445438a8b18d2380c6938311046e03ac198824d1bfe4804b098f2f274219946ec81c90dfe5c44b87826902821b5436d960f0126028405481fd236a36ea049c24d066203ac188969b0f9a1f4c3e887ef11461fec40087c30f92084c14e84fb09ee1dcc06a811902e2107c411842d105211f203cc31d067a1ddc8c085470fe202443b783190a4207bc4c08985180a333c640823706623334b2f92010d023cbc9d086650cfa32e40e480c1052a3fdcb5e8cad2bf20f0c21487cd0fa6024c3f788010f8620f41098251049e0354a1580790c5a18dc0b74ff79972333c4c3865303fa054c0db858d0e52330c9f484e9193e361c1bb807d1ed50a5606081c906620c643b78091014257e43e687d10fde20043e48213052a3fdcb8a81169fef01f464f41ef8a420c743f89407063a1fc419e877703de3fda814c62b03f93fde290876f2e1537f619893ca8e9b03ac13541ef846e0c7419e8777230222542a387f101220284b4d87d10fee37f49008681274219f43a68f2f03aa07bc05a94cf0022003400481c32b3a1824a7081069e5f151c900867d27421a0418e833d0eee460418196890f26193496e474d863a1fc411b80a12d361f443fb8dfd27421bfc2a392010cfa1a043da87cd0a420c643b7833d0eee225404880b1015e194cb4481c903de5c2436c96cb10020934abc80eb24b25afc7fb8125248640a40e18f2f021a1d32b5fc6c50dfa1824b4881c2a4b303c492c96beae2b137c64f515799a20c640ff83030c56196436394c9117a1ee429481e322ae0ff4b89c0e50911565626b9594ae230c443f987f910021ee427893e4ae1f03ac18896ed04ca13c43df570d9a4e09340ff81f9060619640a081512dda145436381e307fa48a424446c78d8e1bf296ec54727421b2c96e5407a80e46968d293e4ae175c140e492d12e130c446338d2527ca0cc412687d4ae0b14840fc96f58606050412596ed862203acb69d6d327c95bae294830303f60fcc0f18512a80f0c44633940718315b2e18882e522f15a268c0830303f61e4c36581530b1937f61888d23280e37f2af5c1530cb207f2a21c3192885574e18891752ba65be2ab4c04101e14a6e05881f88fe30cf4b4341cd839a04b2366d189101d083e366846304bd073610781cd01ea2d4418e83390fe21dd40488cd30622074c181824b01d64a6c6de851f015253b43e987d1107a1fdc13281412a3a18acaf5529b8622196c8bb81ff0da20284b6547f18122334c703831d03a603ac40496891a51083e0e6820f0fe20244578831101ea074cb71956901d64a6ab71c3250cb659f48bb529b8eea0d1419281d30606092c18887d30fa220f43fb826904ca1b440a0917703f607e4596862b0142147c94d56e1acfa1e1a3f8c20f169e1fc40488af10a420c4458896dd865e56c23f8c20f169e14840488af1039a3ec407a831d0a420244578831103a603ac9f287d10fae1fdc45f94c90c5607ec0a087f1160a093413247f185921fc2b6dc25b056d5b560bd833f232d5ace19796b2ad7b02a465655f9a9ee3342ae7cdd501a2034c78555a3a03250960658f7ca7c702140df4dd59fca033c7be420f841e04b2460cf7d20860424833425d8ef2097418148398b02161c34547938b12008c12f44f58036003405a420f839a03d418e833903a6024410787750606092c6ea880927b613d46408cad199a147c054843f123a330c2a28793107214ac22d851307820f8c315917f2a3a025ca124793a2924f8a27ac0f5039a083c18e833903a61dd418188091baa))) (q (ReplayFast.packedGroup 6 0x167c81885d32ea6184c35886af21a6435443e867b1f8d21f61ed8031112221f233dc0392a3256cc8609009257a225c33d5753aea21d5c85c8195037641ec9a281df03d2079c8698fc707f602e2ba8c75721721d54ba84437a1d60e54880414d8eaa1d5c867814d0b521d5c21b5031aea6053221ac2632061053621a85a5029a5d54a038d40aeab053430585a52eaa501c5935755848a5d520a6c7570b5616942d49755029a42e4869907b0c6218cc8d4414daeaa1d543a887570b5616942d48435029a0914bae575f91724302baecc8b21ae434c83d863104c634d481a974b0a52120420680dd2ad10536130858f2172434c83d86310c6600dc0a6575baeb61c9c3908d8eaeb733cc38f8cfcaeb3019495d57578f9e23b2baac6070c1610d4ba98b23048634f2ae6d5cd28395d4e3aa87570b5242e4ba8c5d3219e0e541d78f5d25ea4302ba7c52309015d2e286850309015d26291848127bf141c2b250c3888610f46ba44358eae182c8618434a7bb14a424050c3811657fa5a5c453219511563938714886b04ac21a444b80fa2c8a21bcf5d075e42e221ac7550ea21d5c2d586070b4a16a4305844b086a10dc86790d30c6601e422a831d27b9115656084cd0a524f7c562444181163e1a21bc7550ea21d5c30385a50b52182c225843516462d2c86784cd2e922d0a21ac43721862c8c5a584db21862c8c2208b4b086a1152861d0c308832c6c59684db165e2c6c596844108ab115488b4437886e2c8c58d90c38c62434a21bc08b086e01f47c384d521862caa21bd74b21de5d443188437089e439aba5d74b075e0e9cba786312ea31354291848108b62d0aba7c08b089e3ddaba5c08b2e99112e3a885a52e8e182c2d486070eae1d54593974b08965d3c045807d1ead5d3eba384d5168e430e29193de88975d1c5938b4f09b65d1c5998b2716aa112c21b90c2ae97182c3a885a52e8e2c9c3038b550b521d540958b4f08825d2c294848709020394286845b081a2d1c05085310a3604748d7854cae9b01f47c3574b899a2d1cba4c52927bd5d1e18f87869fc33fa42b18fe0a29b148c270914caa470c840a79522a35b14842a591ad10ed5bbe43587cf229653dca6580a12ddd5d16126891cae870c34a869541aa8221d2ba0c8ab2be55cfe3279406ae7b13742a9573b863e5762b9cc34b2b155cde2ea8388ae6b0c1c1a657338622047ab98c33529fd5be61639244a72b147c9ca417d868a05f2150c05505415b1e18596f88dd30c94374553b8a6a5b1a0edc1db2a754f9e19a93e6a9c700cca7154938622524ab97c029210d1f9602f87e4a52301a494851bf8a3246fab94c30b2e514f862d393e0ae5b1c9c25f54038a6a500c2a750ab9ec60ea47bf501d89ba13445ef5001a1564004105901cae570c5c3bf56f9862a5be293fc13b24fd5ca6b228120ae4f11d41455725a3162192b91c7cf29ee028419081ff05fa4fd2b90c0cb019203347814ef981a6034477c571f80260024059571d8bc61632b8dc4db177d5c5e26e84db1b3d3c66b8b8f19019e3e7ab8cc2b3097d5a86b4d8f632d423dfab8bc0c901963c12b8ac50d0a061212a01d40310d15c361158baeae1714d4a0e5709846608f45ba5705832e068c7a456a382725a8ab7dc32f11655a96b52923aadf30c645d6530d88be4c32b75c07d022d5b861d890e2ad9719449f755d38162574c20456bf86c616242bf8739097d13665ad84d916515af61b185890afe1ce426456ad86160482b4dd69b21da0e6488156a3827a07eab50c3971ed55a6e1d283b121b95a2638387131ab9574e02595d2acd33bf40688f54acc7234c11e88dca9ff14d4a7f5641966a2cc4a418afe95132a24b20819f1e8d59065448f58a0eb41d47a581971e8141d60d1819d20e958fe1b9800f0b19586e11e823311f14c3612a930c850b477c142556584f65592238c4dd09a2136c6c5428589060a14240446988e211a2b09d613048608bc611561395ae08cc584556b864255aab07c7cf024157e66a5951b175557d687c9115074a3dcaaeec3db1761554e033933684eb09d4aa953178eee094c98b55d3864201140249522ab3b0bf4179828eab2716ac2d3923f03fa07ec02095f4ab17152409655798b564be2a77c22b18512aee55d94eeaacb477c13e8486aac34604ac58302a9df53bc117822b157d53be5b1823b15a942ae1068209215553860cf93a8a7e70cc49f954c9906a154a55dc23d0466090c55d54af89ba1d3aa4cc4db00fa110c1dd543b80265592a1ac5890afe1cf2370c6e12d45501e2959662a43b487409453cb86321f3c8a594f7299240a60509028a7671f343f993b2a77b147c9f253b3862203ac9f282690a2a1b443c442a386060a8c10d52dd8d1e480294dc5b50df9496e16382cd04bd490e2d88168a43b0ac41815161869254e4a3181069a47036c36d42b18562348a7fbc039247537fe00595dc9ac74594ab085128dd3195c37487869a47037c36dc6cb04bd0a9629d80c10db50626295848080f3024403c8ccd1fee091c578407980f23fdc6b140798312091c03c41899fee062490e8d2309ee36dc3ba831d01220c4407594ed0a3e1f443e481190222132c079916103a60ce492183532df60b64181854508b60a942614d239bfe5be46ff921d063a496c0e991571a460934b56525b9fee458292cc3332cd1) (q (ReplayFast.packedGroup 6 0x3b927f0c7790eee1cdc39c848d05263f0a7ecc7051ded3f3e5098707134d3f0e8f6856c9f331dec3bc835f2cd53a763a28f9908ea3a727e0ce831d02535c7444fbf8ef61ddca734fbd9d6e3a9476b85db1f253eee25887409f6f0e941d88ea09f6b164434c85f6938f3b0c4deceb3073238b24d8c9c713621c144de4fb39f66388475b83991d493ece7d98e1b07463a827d9c395075e38727d0cf9f17da31b41148d669f3f1a847784f9b8ef61ddc2ed86949f331d1c74a4f97836e3a7a7cac5d90d293e4e3bd877902720d742db858c9cff1dec3bb8e7f1d26170c96692031d361a5ca734f199dce4b347544ea78416457271fceb91d4e0e647114bb18b2a164c75645578b9e065c983881729b906b622486af017206b47f742a1836e022a0d6c2a1089202e40d68f0a8953067c02f92e0835b112405c86ad0d2e4bc40d6855700c24b142548e3f1fb23f047e785c1033e16545d84e3f817212a42c88fdb1f8617040cf8bb18bf2220c0cf8061254a002c04244a980c24b14254483f83d248522abc1ad25e2112405c86ad0aae20fa254c4a9072e0e845d844a99f920eb42544557a5e23f6c1cb83a10aae2ec62b18fca8aaf00fc1b985730a4639347f68557258a119c289801307a120fe22480b908421a5c71f81a50b2e3c642e1883f0bf23e8444281e90fb62ec278cc597034a3f047de81e90b824d4c5d84e3f88921a5c71f8fc11f423edc41f91df0b2a3f3a71fc6970b2238fc7de8f9b107f015c41f4e3f8b221a5c2e08e3f1f2e3e540cf803d0bf2220c90b856324263e7c23e8f929c7f164434b80591f8620fe0cf820925c106b6978844901721ab434b81ad107e3f6c7dc85c1017210840d285970bf222143ed8bb103d23fca5d8cbb11766051c90a94dd0786147c1888033278e0f7a41fc83f07423f6a41fc5631fd915760f48fb48953158c7ea41ad80ca00f40d6808685433c6422480b90d5e1ab421086650d2e12a42ae8e3f0ac602e40d4805500ea3efc150883f1f6608cc5608f990386477c7dd4fbf819617040d480551fc23efc2c8830f25c2220c115921717665bfc2b6483f835201541508fb317622ecc5cf83c30a3e0f7ca28883f177a1f5c89c4fb384563e647e08fbb03d2477c7d94f99a5c216447f94e3f88921abc05c8fee8abb0e94b2144a9889202e43578f99265e176c97783890026002429e91fb1c7e39042548fe7075e58bc7e644a98aba12a271fc3b10772138429e8fcb1c7e58be1b9846f27af16cc8a6532f9fae158c1dc8fd49f333c6422480b90d5e1ab434b80cb1f323f649ce8fa09f33032c7cc939d1f453e667de8fd7033e014c2c892e1045608cc0958b9e9e33112405c91cf1fb6112435686af01721a5cb178fef074a170402a807508421994065932f27ae16442fc8883242e4834a5d96ff047a07a411597430ac63c647ca82a123be3e62ba1c2170256308a9ebc0751f423f8446182a127ae071a997cff301960e942e080550cca16442fc8883242e4834a5d96ff047a4cbc0d5812b16115bfe29b8bb10786147c63588430f9e20ec9ca923d07bd4cbe11e81e904563e54997821711860b1c61156438746158c7f3562f83523fbaa8cc2cf2c7153162e885dd038550a62e185faa5c3170c9705349865e1464ba1533d8cd222ca960c6530d7148be18b8633237d467618e9188a2b30c8c2939428a1ab0cf43cf459b8056166c96c489784fa590a40fc32122b256dc34747558eaa207c7b8489187a6113a25dc4bb27d120864108891220e0e7c88b489187460ed488048219f0e3df41cd8f70886f10dc88090e1074e441a40fd0e1075e441a3aac7551f0e0e648774755872a0e8c7b34437886e43bc1c99116886f0dd41cd84368ad31d5c3aa90cf0ad220844488897103e3d7499c90c10736432c9bf8fc72b6603248044897a19e002401f8f5d07461f8c8604891904215a43ab8755219e2244024803f206a3d741d190c10722042482c489191223d7440fc3a321820e4440f4891832a4ce40dd81b5218241ec84b839b0b9e432ca58937f21a63f1c0a487d90d264c1c973900890431d5c2b488211eba4ce48608755219e00fc960909700be173c448905908fa20b43f5808b010a0654030817504124022448c5690eae20847ae8853807e484a410c5690eae033c7e3937f01a6432a2b4c7570eaa433c2b48f5d01964024086812520b1207e0869058894f214c253467b821e40d22b6c5cf245d15a63ab85691f8e19ec06890ca8ad31d5c33d90cb2ea21d4486b90b90b3e40c42e98743007215a4869856d20f600dc93b881b10421a4c44f881f032a18340da9345212e077c44890d526661724860805b07224162448c6930c3e467491a877d21821b749ce856b260e402240fd0d70ada41ec01b9277104a1ec42cf8891112e207c0a54897a1ae15b483d803724ee206c34985d302864cf484b889721aa4ccc2e490c100b622e425e9058912f1aaca624891a68a207e0cb933d212d15b60dd94d48ad31d5c33d90cb2ea21d4486b90b90b3e1d0c35383d506ce207c410888f113e224431d856d0dbe09842b4907b03765bfa2b4c7510eae1d5486790d72172167cba8867b21960f541b3881f111e1a9c448863b0ad2206c90b85d3268a06540cb9097056658bc82c872726925d7a448c1df03d24eac83d467baea21d5c3a890d72172) (ReplayFast.packedGroup 6 0x170c20081a90b7510063a184010bd21d1474e85671de917a6285835f027214143bd85110b6e1fbc77b44018e861de43bb8ea50bd2100475745e98e861d1474985671d5916ee1af81570ef61444285850502723acc99d85b72dae3e4c8ef81df1ce61fbc13085bb0bb60f4c2f485eb1dae3bbc23a8eed0d821b7c44d869324de0e2c73c45eb9f2616ec72a805323be0f4c0ab933b03be2214441888d0d2617ac2f6c61b0d3218ea2f5c3751cb2142c1af81390a0a1dec28885b70fde535c89b8ed524de0e2c73b45e99f823a2c30d86992b363ed22e1c1791d66055cb6b8e7104fa11d474a438782f23af40ab8e231c364cecb6b91df070e17b42c885930bd217ac7128e290ca61bcc5a94387827205e470d85b71ce6385c7c985db1c4e142c1af85050ef614443f78e2b1d7a388c1c382251c3d0e1e7c985bb02ae5b5c13083b30d3e388423a8e290e8a1b0436f889d110a067c2fb422582ae3e6c99d417986be1dec18085110ef2142c17d85050eee0bfc09c83551d7e16541d885c31ce61fbc2c685bb0bb63b04027807100da019c1c38e15057e08947098e171c56389c14c82110266305c60a8c2102f219b438592ca9d833afc1d88e2d1d1f055c99b45c39d7e0eb41d885b50b6215c42ca835505f60bfc1c69359009e01c403980671c2a385c7108e251c52384c2e1932f1c4e186c1088ec11c561fa415a8e8e9d8304cc36082990ade1fac0bc4ebf9dca3af609c85ab1f313a3e3bc87770bbe3eea739c77b0ef20d7cb8e4e3b86be3b0a002c62d000a208a4adc4772e4d055e0ab81ab1d3d1d263bc87770bc21cda0abc1571d2117961d887491d0a395c74687e91d1e1794a7247e98ef21ddc3ac84008e930d7c1d8877b0a22142c28281390fd23a3c3f785b10b6a3a2474686a5251a1d2499147e987621654a5b85e5910a20747174035872e00d22b3c7790eea39ca0abcf9702ae38b2200c5df09621cda0abd15d02ae1f9c40e8ebd1d3e45740ab87e90d26220c4ad83a51c7620ac2b6848d019e51448ae81950ace3afc3a18f9306ea457474f81b9032a1ddc161814f08021cec2c987450bca4d9489b929d1d9d3afe7cf8ebf26ca164c72381f71dd13afe76481f71c79159e8ae8e9f032a49542b385930d5210047cf8ecc9c77395c23f8ec11db9256e0ab869311061f9c40e915d0b863a7c0ca87790eea256c71d8ebd06ca3afc13e929b08fe1d0c7608ec51f7a0edc8f74ec1821e39ba75fcf930b6e0d743bd85110a16141409c8fa10b2639c475f8ed9076e1aa43f785670e8e3bca71dce3b1d7b3acc717c5951c5d38ee21087790eea38ec2c88e7104fa4a6c3a18f950ace0ee4a6b8ed49c77170c3bc87751c7609f494d87431f2a17da71dd4d70b6e0c0417a85050a1e220424281ff26a5256e0ab869311061f9c8ae85c31d3e06e40ca81390996395c71d835d009616dc7c98fbf1f423e7c7cd94b305860b4416691ed0d4a17dc4ad932f0bb23afc3a28ec092b71a942e1813306020bec3ba8777043a1ad475e820b0c36256c6388c6f1836208c38386d3287947b63bd83010a22142c17d85051dd23aec99787ef043a3b9c35a91370d42082c3a28c6c9f7f16442c98ee9019e4aac7234fa19f420edc35485f89f431dec288850b0a0a3ad476687ef0bb63b3c76587451cab1a842fb4e3b9d3e395c0ab87e7103a45745d88eb31c5f0ec494c415780a6457474f81b9032a38bc1db83b907620e9472a8e5723da05540ab82d1029e0b3471d8ea10b923efa71dc0531c76396690285c91cb138ee1ae8053081e081409c94b3250a172475e932f019e38ea75ec77b0a22142c2828eed1d7a1ad43f78fa10e8a3bba8f6d2050b9239647cf8ea11f7f4cbc7554f9f9f36494a72ccecb1d6a4e7472c4f9b80960c0417a91ec9f2b1a5c7cf8fbf1d8539c62c885931dd2535c7664e578ef21dd413e875f253539562e48fbc9c5f457474f81951c5e3954759802b1c6539568ae8e2f1cae4e94029819522ba38bc06788830b92481420782051d56395471c80951f2a49bc73880691f364a947504f959d561dec3bb8f951d5d4e968ae8e2f1cae221440e8bb12531395e5d881950b8617e411b840e9c6716543bc877504fa4a6c3a192d9234650a2717c053032a172472b8e2f01a63b2a717ce5722ba3e4c0ca8e9f0ef21dd42ec80cf29ce38bca2894e508024e940fb8e3d1c66391a9d2c7790eea3b247748e338d524e9494d44018b6e1dec3ba827d029e3ba472384010cc538be8ae81951d3e170c02992d7240a395c7c985d9278e103c10294e724de033c3bb8883242e15b438487130d2238bc168814f059a2fd41148d6c9c5f3a7c0dc8e33024a58bc7174e339c6658be0fb86bca9cf034c76753c79f26176c0698eb49ce709f494d4e57832a014c2e4915d240a3e4c06794e70bb617649e38e571d8249bc0928e72a78f3e4c0ca915d0b86014c2e493c71106033ca7385d9242e4b5c20782051d3e0c0417a87770ada1a4435692851c9207fc384871324a60b446cf54e78b6e220472253c7832a014c2e48f930096457474f81b928a24f1c2ec94b31dcd4f1ea2880530b923e4ca7385db278d539ea6b8ee6a8a31a9418753c79f26103c10287770bca1a4434b86ad061e3baa9a9c27b24a54cbe3bd830105f61ddc2ed939d04361a528f6d285296607fa8aece9f0372))))) (q (q (q (ReplayFast.packedGroup 6 0x16477394d50b62391473987ef00623a2c777926f1cf20e2c76b836b24ee17aa02cd1cf06020bec10e817902ae271a01ac8cf06ce00d420281570ef61de409c830f00b216ac2e892330b1a00449aa808d06020bd40ff80cd1cc6230c44d92b51c5902363bd87750d56197202cceb302ae170c1ea83d700b23b7ca6a8e4080b33acc2e183d702ae22341878eb30b861a8c2e083d502e21a5c1b381790dba1eb40cf84131d323a2402c8827011a44dc3a28ee882e300d4202817117623b7a2e1c035080a05e42e181711c263b7c3538d749c27170c1878bb18d461dec18082fb0eee1a2c34885dd04351eb62e0817902ae39745d885dd0352384c7298827011a4e4c7308e5f1c9e1d1498988708d470d9c0ab88c30f5a06a43518e168f5b067c1b345c3806a1af401a84050b620c3c1b381570f5a3a440ce8e9106ce067c711836702ae067c74b808d1c4e170c7344bb19cb6067c72847ad8ef2230ca5c8a230826398a187c30f1de11da60308e8e861f00d42028eb30ed210441878179176205c476f869f1afd05c63bd877502e10c3e01a84051d661da420881790ef61de43ba81391c3a16c4331830f13fa507a187ceb302ae53542d88e2f06ce05e471883d70352067c71b8e111c6a389c046803d0bc20c3c72381671c9209843d64e31882200d420281791add38be0688e409c3b00d42028eb30ed21aca70ac3d714451da6208877b0ef204e42d587690b1a288c1ea83d71c291da6208876897630f5434d8da68ed3175c0bc830105f635bc1ea83d70ed23a2410e820b186d1a8e030933686cf3acc01a840502f2055c1b38bb1119d0d9e01a8ed106ce039435196569c2b3bac3b4c15711191a8e1b380e5006a10140bc81570a0a143c24485b50d462c6c0ab81791c3a1da470a8b2509ce2c8270ec4e116362c8470ac42516391da63a1817902ae1da458f87770e0a2ca23b4c17902ae1da4a6a8e1501a2392270ac7790eee41e43a487371d0e17649998ee08ed31ddc76f9079226d1a8e3bd87750b8248f434b865d1dd50d9e01a840502f2055c467836707ae2c6a1b3c8cf02ae39bc9c88035080a05e43b48e151c3a0f541b3881d110a3b942e086a3240538760ab93910ed238540bc8e9f1c4e16c476f9365110a220c40e921725b20d9c0008429241938562ca859f1dc51da670a876902ae142c17d935f2c6a4aea3b4c1570ed253540698e249c2b05e40ab8bb187aa2c6a467c0351da12236a6a8e4c8ed3034c708430f82ae0f541eb8e6b29aa38c201ac0350996055c446830e8dbb06a4712430f806a132c282850f090100d674f8035061e3bda2e1c5050a1e5c4a254c7790eee17841568738861f3b7472b85050a1e12243ac85c302f2055c713827b0ae20b64156808b061e388c743819d1fc10c3e7168e9103423f8201ace9f006a3b7475988cf0b861a5c3b481570952395c2e583570a0a143c1878e2709110c3e2ca817902ae15c42d89393000a38a47748e8d2532468c18740058b2a1b043a285f5110a207444e8e2f25b20d9c36e80051c491da677281790b96055c2ca8bb10bea2214441881d242e21c4717808b1c29016672e8ea900b2165493e44a9807a0af201ac0350b8605e43bd87771dca3bc475985950ed23bac35286910d1608142ee84a91d212ec670e8a688ed316540bc81570ef61dd43bb94d50b62197472683d300620da440d86930192398c46186911d220814a704035919e1a843b48571119e3b7470e85cb0b8605e40ab8a69176217d44428e9f103a389c77a8eb3006a39ba713c04726f1233e2e18ee48ed31da44674e1d9cae3a7a467c1390ef21dec2c685c31dca05e43508a0c8ed3170c2d887691dd61a6477247698b8616d453485b10b1e172c0bc87691dbe17d4441921710e24af473b81251cb91da62e187690b6a29a40bc88cf09c6365a534cee514131d1477a48cf8b1e170c0bc8ee50c36172c1ab87770bea220c50487a51b121c2c6cd47698b961bfc2e1837506ae05e40ab850b0a1e3b4c75284bf0b2a233c2d885b51daa3b6434c861b0d821d142fa88851106208c90b8133152a21c47428769272639d2467c59502f2055c3bd85110ef2142c28287750eee143c09c858d119e3b54a6a865d2a020f4c01886a106d22a9c534881d0e0a4c82467c6990c36233c5538a690e0a1c2c963488da722595a2f5ceed272239b22e1c5eb111a055c2d585c302f21dec180877905f604e403d88e30b1a175c10e89c78eb63a4244dc19d1d2122360ab85ab0b863bc23adc20b15ad17ae0ab808b1c5905e61c3817923be22322e1c5d1273510160ab85110a0a101ca6a840482f30e1c0bc89c70eb6170c0ab937b27220e1c0bc8f9308ee174c44d83f70bd61d9c30b489b9c4e387475a83b51d6d1d6e2e185ab02ae1d6c30b86150ba217aca6a889b26fe1ae2713ce271c3e0e6c7104e27873e0e8c762489b870e22360bc89c68bd7055c28885050bd64cec20386b108191d6e2e1838702f2055c282850f111a5b5c3ad8fb2911b0bd428282ff0a1e1bcc2428761051517ae18082f529e9170e2e1838702f238fc7118eb9073e08961128ec68bd33edc70e83971c35170e0bc83870b76170c70e8397044a386a2e1c179070e16ec1d883a5044a3a822ddd2231c3e0e9475a438782ae022a0bcc179070e10060ab955282f33afc0bc83b70772) (ReplayFast.packedGroup 6 0x3db2209c36106c6104a351c35f06c65cb22c8c447154110de2929488870f10041c38405880a0d7c1b08363086e225c2ac855f07263b0c2894437886e10141af8edd072a3b0a21bc35f06c20d741b18437082715842ad8512880b0d7c1ae8405084210dc1ae85590abe3acc8b2438788020d7c1ae86a3070e132c21b438788020d7c2c8838707560e4c3d58f70870f164435183870ed21a8c200801908264ac444388e787323df2443c6a306be4402432c3b1151d104e3518387080216142bf857706be162420988870fae22fca6588650c560f6cac68fd307320e5c0fe8f0303763f7a443c6a32272104a3b4c19506ba154c43587cf22961da447694f710ee532c01680a10b3e18ac204836d104a1ec40a4908729d625e40a7952d12211646351835d21d60d7c1ae90e108020d741cf87ab1ecd0e1e00c801101121a8c20083871efa0d7c2c883931ee116461ae8f66870f1a8c200835f06ba221c2c8886b070e154c1d5839f21c10e1e1d783868b2310041ae87cf22961644a7b94cb014218ac204808111cd221e200808111dd16461ae85910ed243aa351c6a30f56221c477895b0022008c00f80191452100405a80a900fe3c2a4adc6a3110e23bc2bb8011003e17ac130816712b60fec059822f0486255c4f081d3063a07ea4adc5290b0a15fc2bb83610b120d744e3840d0da25984ac6865300f1221e3d586a312b6221c54249c786c20d741b1852909121034072862b0bcb1794476495b8d46256c2f5840106be008c008835d04c203c47989041073240ea4adc6a312b61bcc075898692b703942c2857f0aee008c00c80110b120d741b1801f091214a451480eb130e0b44146814f2b1a1eb6b92951a8d4710841ae844d0f5a1a8a467c31d0fe11a8e2a984cb0d45227636e91388f5700640088084826f21ac2a94135826a04dc3d5489b8636546244bc5630ab2157c7689164911b15048b24887a5a217aa43ec31b0fdf094c16093f48d470d741b191c30b861a8a3d6c86b0f9e452c47694f710ee532c07280a10acf1b442b347698f9e452ca7b83db2995166e2cd8a7a8eb7137454d46dd81524f22351c5292c651016351856108091a8e1ae90ea8bf307ac48845f58862288a209ca2d0a52104a2f5c091130d166ea4f835f020a5afa2c8c3190f9e452cb0694f68803166c50385910a420d7c1b184010bd6154c2a8852f0a6214d45018a1f097e1c7c26e8a128bd716441ae886b0f9e452ca9f88ec8803166c5038591084227f4212840113f117968c594ca8b3716441ae83630b3627e429284812386170e36880e52b55166e2c8831929da1f5c45f88770da20d741b1974e8b230c64008801f099616444fc859b016a02a4a7687cf0fae21ac45f95072996281c1ae8fd107aa158c7f2459b899616444fc859b0632148450184e1140e153c2dbd53d10d5166e2db8a0309c2166a2dbc53713f916462c885b70ac6166a2dbc4130a4a166e503853313f916462cd84210ac61644503459b8a420d742098525140e5bbc2a7459186ba154c8d6886b0da21f3c8a588ed29ee532c07280a10acf18ac540441386c20d74a4484070c560284add440586ba3acc2ad916488030d841ae83630a521204b3784070da218ac0509658870f0d7c1ae83b50746436a1b5c75d0df90a9e15392e886cf15c42bd8660862f165c2fc42259efe06947a041a9862e18cc28c878082f30f5ca6141578906502c242408d872648c49ba40318bbe21ea002c723097d0006002815700025b5c018827d2722399c1c3810f1c3100160028edc8063055c00080051d3e16dc71385050a1e1212002c15700025b5c17a82ff12b60234768800103521dec1ae87790b6e48ac77880011f2606a42f08ef702f2055c00096d704fa012ca5991df07a6089499d81df000a3bd47758593006108960008f930352175c0468224835302340008f9302ae4cec7cd81a91d8e17443b091df2582185a0d4c367011a055c000933b1f363b3cb6b827d1d9a1b04741826102f2164c0cf8745035250a21b3c15700025b5c13e80011f2617642e985df011a055c99d81791f363ad47668e831d8e3b2c2c994be861f0c648b994ca811b0e1c0698157011a3894a6a80d11c2106a6442889d0dbd02360698e2d02ae000499d862b06020bd40ff850b05f61da497d4035887a36fa018d003110e17b2000c30f1d7e3acc00080351d8610047164001861e00040188591011a3bc43bd87770bb61a5434582050d2e473c0d481790bca014c970408d800205c474d40058e86159c5044001861e100418785bd00621a642c881790002386c0d485f911061a4c00291cf1d010016105840e80030c3c2de80310d321644315817902ae21f474f83671c22225c7148001103a221496685f5011a1d0c3a284a91c5500061aa85bd02f2055c93b8005000238ac44c91b11c2d0d9e0bc81a9259a221440e859a861f00d47614031806a3b0c0ab8ebd00623b7ca6a8e41019e554c711403186be1dec3bc81390062176c2c685b11dd505c68e7932e806300c48e7808d82ae067c0d495531c2d00c6018817902ae0c0417d81391d523aac2d88e731d02016610e875a80630d7c0bc81570ef6144428585050272016478c92cd29aa16c47228e730fde00c47458e7f1dde38cca728eec80b3220c3498885103a0d7c0bc81570ef6144428585050272)) (q (ReplayFast.packedGroup 6 0x7e4181865d040e496caad81669cbf55541a94e598abe17aa71fd60f10d529ee4d887070e1229ea71ac00103f538ae1af835d21d644041cb911a823b0394050811c95730d841ae836308d611a472c45e98bd238fa45dc31503d604822c8c5910b3722ecaf441898826048c29a85310312166a2c8c41308a21642509c3871571280e000830105ea07ea2c8c413024657a43bb8755141a27f42178591070e286429591648b23104c09185910eaa284c2a18a03099e445a712c5850aee0d841ae9423080e1024296865e8b23562c83787f1069217ac28a958b2a72151c9009463004600648b090d50dfe04a41c389c114ea164405f86650a6213442a680f910d259c452c483f863620fa556d47527c92a4e3f88a8d888e38d24b2c38712c92a1622390c294fb0e947b04a63907a21ba516c32d0699099e1928266930f13dc44947f1ae721fc24bcc387155925161c38a5891f703ac4cb48df8692518a46cc9792a3623fa46bd493127d1fc63f888d711be540c117894491af15fc2bb80230032004400f95032742031c0c79273057a458446b831d2cbe397c3aa861511c6252c4fe80c11e1d235e46c88d7045e23ea46cc23b045623623f8d58b130e54e43f8831f1c4a15244c3920b09d1261e3f8831b002215dc18e816905e60cf42bf898705a61834b3a945d0d0a049c1104987803215fc4d9868523961fc418d8577063a00440b4835112af006400893e28fe31fc4b2f960513661a1416689570032007c063898693c3146428b8a3a93670cf4900879d0a8650d24c3c5770b121bf41ae8e6b274249cca1a84b5090d255e29585ea92431534477d1af292522ee29485ea910f14a4244483f859e0d4a2fac43d0be91fe60a187f3849a5bb23c1c2c1110d17ae3bb965289e30c94328878684cb14b471541238246278441f80790b0a15fc2bb80110b12007c119823d12ae56340e984f7064a194405a81fe844f04643e488110699048e2c2857f0aee162451689571ce2048c53e826505a6089a132c5890aee15fc2c2812314fa39c451689570bd6261c1888e67150a39ac7398265058e26cc126833104d21fcc8a487fb2c065a345498a630a864b72132c5890aee15fc2c28a7d044f08c447741238bd6008c00880f1044e39c451685eb130e09944d9824d024509964c38e670afe15dc00c8011058e0b244778167031e2a147398265205e065c81642658aee16249ed86fc82db1944a2541239ce228b44ab85eb130e0c44733857f00320044091826904ca39cc54282d3059223bc0c789b302da068c0448f22824739c451689570bd6261c2bb80110ff21ee42788a8505a60b240b389b302460cc40e4971089e31fdc45d87f90f7217ac4c38e671ce613c447693e5151a1454a2544f1844e17ac4c383110c56194454685210f05048e113831d0bd6261c1888e6703f607e432880a1151a148409142279ce228b44ab85eb130e0c4473385770046004449081690396089c16982c701e22a144d9824d0662399473982690fe61fe440087b909e2079c0914e7386ba0d8c36886d91cb22a32732ce650f7f1efc13242279242255c11388ee9ce339c4b3d8a8c9ce31df441f4a2d945a2a4ca818078945b0ce451685eb1cce008c0088e7106a60c744909423014e03c47d34e719cce15fc2bb801900220b4c1648e6b010623bc0b38191149701ec79181971e4128b641f8771067217ac4c38311004616243ba831f145a23bcb0289b304be093419983032d8a4eca516c31f0bd6261c73385770046004400f819502ce292cb9d8a2d1cda248405d8143015a03c47d24e6d8ca25472735c023002203c2525c195150a1e3c2c2857f0aee162453e86110be2292c34591328bd709842f54e6781ca03ac73389869cd30b049954e679cb620fa730c75d090d394e18d8e529cbf008c00c82af254d3976191828a9cb70d741b186f91cb314ac2444e57a2e2047a72ad0eb07b63f92729c25305820a2a728c30d2bf504de1c38a3b0b0a15dc008835d003e02ec3318931015a546c7e88ff30f9e0f5409b4e4f85a2053c1464e49a35e154a722c9f9015a242a4d3c43114b1167e2cf916492eb0cbca7f459fac66167c00082f505fe25d4144877514620d7c761835d1d6600640088397137a4d3c7724975934e391c4ba49a78eea391c50c86d91425167e1ae8eb30b3e000473e835f1d861ddc00c801106c61d0c24484e31c8a391c99a8a1f140625d440e88851d3e5d143b089a71dca0b2c92a81a7011238b2723c35f1d860d7400c8011010a26f2722c743000239f417a82ff04c20a243b082d125763b9471681a723c139061b083631dea144a71bcc6b11461f3271ac431149d38ce21e85509c6303cc0848129017e0352717d1f50a9538ae1b0835d28c1387618896dc911b149c3ba888c882738942098e1c9c53149c713c53f0ac938963aa8a3088271dd42094e1d8eaa4c642938a31870e2862488c911146218e449349118c6218cc4884e1b8a7a130270bc3392441384e1ae8e13072a0e848784e1386be0d7487083ad221520fe1c38a8c8b3b167441f4e1183d253725d8c1e90aad28a60f68a288eab1eac3aa4a8f83ce3fa2514c3db12212826a6488bc940f5a6c1d183b9075e437a4e3c5430a25256e1ca83a11ec906263758188910f0c6cb2f418986ba0d8c0c4475586ba0d7c3aa4769875a) (q (ReplayFast.packedGroup 6 0x23cc4d3807b132e0b0470c92928f5704ac28d81228d5714d471944af9c5e4f32132c9790a36284c26e9483070e27020c4c267010f1aac837812b0246062428d808708420994257855110d61f3ca3888fa895f04ac091808708421aac0c4973b0a3609942a6886b0f9e248443188d884cb048c29a88d6831304ac091851b031221ac3e7886922921aac257947104ca151c49c949311fe146c48a93fd1cb60b7c072811e84cb04ac04386ab04ca11442969164831304ac09186ab010e108409b85510aa614bc265920103111aae0958123070e24c4a3c8a588bff0b049b7459b8b36238a2fac7610ea91616169942c8abf5a3c43544afa8e2249a1b0c5ff034a065c84a435d899e51ea05bc31f2d0d021e04380b71c4902ee29a88f6816f02dc095812308861eac1af835d11cd02de043973b1461021e09581230bea0d7c00c801106ba244405d90fd21ce0d8404380b686c30d7448880bb21ce0d7c87e855f026e15fc2c48361037a0b4c1638f7713661ce41cc8a1f1f9e44da1b0c9110176431a05bcf77073202da05dc5850aee004433180bb0d56218c0b440bb825616142bb86610cc6157c485860d01761d54132802300220d840de82cd09d203c429584af11811aae2c285770cc215fc331831f1216581400c86ab2396255a485c55f0b0a15dc33180bb0eaa0c7c2bf86150ec2589205dc011003e02ec7228fe48abf16142bb890b0abe1982485c91106be0d7487e90e722320e5c05bc9f91216004400f80b72491244609b862b12221acc715892c922318ac09b86b90afe15dc48886130c1e0c7c4d1492d921627e431a8a0c91f7137449646ab826e16142bb86b92c720c7c331455f826e1aea132c2650eaa04ac091890b28f227f220ac3350cf20304b16426584ca10543ba835f06ba1eac2f48a30882b0bd428582fb0eee04ac2bf857706be0d4c3b084e90c2a581409296bc84cb38ec731850b0abe108426585050eea1ddc0958123082a297c52c89150a6a14642a5886b22965cac3688264882b04dc20a8ef08abf14141ae83610abe1aaa3d9c7b30f011aae09b835f0eea04ac09185850aee00441ae801f0cc602dc3558ebb1dce3aa47648e4308223852355c011003e02dc000877506ba1aac21890871d4628a471e46ab94b2288c31c89148b6f0c0471a459f873a0edc7af443794f626c4559871314dd1016b82908687ab101409142658b3e390209bc26502460f542928137089210dc329835d06c2157ea11840687ab16dc1ea86aa8803068c0cb81a51e990f562db82650246104c2c285770022007c2af8559016a23ec331916501520d742008e4307aa38e247dd16505ea0c04446c00103f11aae1c38a3a8bf341c40ce8f3a8b6f09944468122884b0cbcb9444018826158c2098e3d0abe15648b242658cca10944d5851b2df6199413284251356100428d89cf0a6a22cc2a882df0b6d100647d89ab08023b4413281370022007c05a8fe513a617e488e86ab1c5639122fccfe506ba39542fc49d3867215dc01180110b120c740e9963903f20c0c13a925b02cd26ae13285f493470b4cb12496d81522902473d0eb11ce4402212c1370fe20994520896d084a297a4b6c96d026e1fc41328a410a2e1004332855110d221ac451883b14be0f0c20d89a30d7a18ac06494869347199409b87f104ca290452f83c312da145c2a888691146106c200835d0d56447472a9425003e533a4b6c13711af1fc447b4401826e1fc446b840111ef14cc52f4401826e1fc413288d71482100428d88f710d61f3caea89f491ef10842a848d78a6a1dc420082650a36108433296fb116615444e7833310d221ac4d1914911461e444e983c30836105c40280bf092e56844ed44018802099409b86ad0a361abc21087f10cca1a8c46b85351166154416f833310d654f44d548d78d460c6c2bf801900220cec1a98a13059a5d1c47b8083032209f4b0046a3863639a2200c265026e1ab43f8840113c2284a200c40104ca04dc28d84210a6a154443587cf0d4628d44bc951b04ce24b2351c66504ca108435181370d5a146c45985350aa221ac3e783350022007c46b80b5234e544c46c46a38802099409b84210fe219944b686a293c329042bb8011003e099c05d8169127202b47f981e91f711a8e51a89eb0d462aca4b6c137084209943f884dd0aa621ac3e7896d13c2099c28d93e511b125b64fa896d1c2714d4a894a75a11a067c83b49e1826e108413287f10cca2784b7d8a128d47145cb7d440184ca391c4f081370d5e10843f886651c92132c70984d1004600441ae8363080203c450988b314ea120c19984ff0d462702724ce470842269c1c389969c8f04dc549c6ad280d269e7249492930f297c4ce8533124123ee09b87f10b0a15fc34a459b86be0d742f54265826e261c09b87f104ca19942c2857f0d2a166c4a245eb80fa3d9c7358f708b37284c29a851b070e22cc2a88a1905be0ccc435947913821f3c4988e47252623ec08f459183d246a2132c137084209941c389a6826f396409195e91526166caf485910996396409185eb0a5217ac29581369cb357a472c85909cd70e5c7c44e678a661532488c911154224c431a8a3a9ccb48d43ec8e108cbb0e1c479459b8b22225caf485850afe1a3c2cd801f002202d409681d3068e1ddc2c28577004600442c4831d03fe) (ReplayFast.packedGroup 6 0x4ac472681f90a22530c01786ad07a61f641b392348067018c0008e7d0b2e179c23a8ef514d253943f2888501b21f6c0198e6e87b7015c761839710a63aca044cef700ae3b0c0008e7d06020bd428582fb05fe143c73d84c90936022474882bf10e60a641cb839d1d663b44a5881fb1dd607a45c9408980ae3b0c74f81b100ca2c7c0448397007e3aca101c001034a39f202bc0011cfa015c1018ee50336224a101c0570b12065474f85050a1e175493484890a0a143ca55848480af3a7c02b8edd04060f6c77285d5071e11dca558e7b1cde06f40848e2c87b7080c02b8edd0fd23bdc74f80011cfa179c2cb85bf07b639bc01987db110a17b4768847514d21aa42fb45ed9d3e015c76e8203000239f42cb83db1cde00cc3ed88850fba223c3f48ef702e23bc43d583f70bda39323d5c5bf000239f42cb85e70ef61dd423a8a690bee3ed434b93111dd517b60008e7d0b2e0f4c1fa8eeb03da17b23afc03308f311dc7374033800239f401987790eea052ca7182611dea1d7c92643db8406015c23b8edc8407015c76e87e91dee3acc1ed82031c5a1eac7728479071639ea23cc1091cde000473e85a308f23bd499a91a329c9225e40e93348f574dccb24420387b6080c3d58ee482f3000473e8179256239323d5c067000239f497892b11de24e1472643db9d661fa477b80011cfa0f6c77283b11c5a019c9588e4d25ea178c748802f0fb203243498e6324de049473d43db800239f475985a3006e015c76e8e9f06020bd42ea8761040638b41d58ed1295a3bac0fd8e110fc247741b683d307b602e472642038baa015c76e8e9f0a0a143c03381bd257649ac24440578fd23bdc28582fb05fe143c26580571d66080c73d84c3092a46f474882bf053233cc1d683af1dca22e4716420380ae1fa477b820326ee3b92101c0011cfa3acc2df8747075a483c97b888480af1fa402b85e30baa3b943d582030772214c71642038fd2015c2f185d504061eae77b8ee50e8e3a44265850b05f60bfc2878e7b09860afc24a82991a3a042c3d5876280af132c3f48ef7000239f4285850f112e3b942cb8057296e220c34988d91cf6130c93791bd1d2123663f4889700ae080e1018e2d000239f477b8ee50b2e52dc44287db0052052c130810f297a39ba101c0712589015e3f48ef7112e3b943a385bf09963a7c285850f07720ecc7168ed100ce4bbca58838d23823bc47758e6309863ed410188831d221a4c108805702e9225e3bd87790b5248cc8ec47e98bbe1fa497a8e2c8fd30e4473d8e9f0fd2043476e4893a39e3a423d5c47f1cdd1e2e3bc87772c4d1d6e008813b0ef61de41d083951dca3acc2eb85a90b19184e0008e7d07360e841ca8ed11dca3acc9bf94b11c9a052477545ff8bb21de43bb91870e8212341c183a10ad23b922c4c195000239f40d181971c5a5d6474845119d663bac0008e7d0602144417a85051c9a080420681ed2bb915fe218913a8aef116c2708480886f00440ff81fb012a4752209c319015a50da1f3c2fd05e60a1a025c04b26764d5c9a043d58c2e174c0a68612870f41f4843435f847209145e34123861657ea008c0110246104c44b801102460d7c1ea89fd070e10a450c89f927da224a1eac01107a90d7e1af8a0d085a293a1afc433088a27f2132c51b2a1a0f9c05d40118a92004409641899cf6126c77b41378a7e1e6a05dc30b270d021e1a187a0802304dc00880238a8e4802008c011031204ac5468122802300440118ab320de284a011c011010e02ec13284f712f21eac01142658312021c1c384f7154102ee008818901762a6c0c4838720de2a8205dc01101760994334896120de008a132c189025604dc228911e817706240958123026e11448ff87ab14a5008e0958123088e146c50985f512c9004609581230312008c0088743010e2a34132877501760d7c3ad8aa70b12146cb98948312ba4a4c4dc40bb8256048c05d808714be137428d89212e62520c4be894f252626b21afc12b0246146c09581230176062454680870aa221a443591491076460c26e898706be0d8e32d93ee86bf29044b693ef0c56521a132c12b0246008c05d8189151a00443a1851b142609944a284dd0a9a21a48a4878b0d461622011c1370179007e19b85fe802304ac0918577002204dc37f954f06761d0c1af836311b2006421b82650a8a12fc3ba8ab880330b048f34011810e0c742bf80230032004400f91cb2c0a49fa46cc12b02461624223973d10d2452432e893f133a235e29a94168cbb13744d345898256048c0c48aa71c26263a2bbc6ff0e860624043812b024604dc2bf8019067247140e9859b2a9e2a342c481910aee1d6c09289a70bfe263a2c4c08703a604dc8e28339063a04ac09196d504ca16243ba83028aef021c18e857f0aee00640088191024a17fc0b381fb03f248ec32d82470cb91fc622385f5866a4cf22c4c0230022162412f916d29f6196c91d4207867a081a2cdc339232d0626043831d0312268c043831d2c4a006400880830afe021c18e818922ae1eac8e58577059e059c2cd85f50eab1d84b0045f58eaa08bc4a5459b80320044041859b0bea238a3d5c087063a455c09b857f0672074cb64957e831304ac09187f1010e04dc00c801103121eac4bc82651426137429a854f10d245244a2843127ce2594b6a8083070e)))) (q (q (ReplayFast.packedGroup 6 0x12fc2698dee80b33a7c02b8ec3005e3b9404481b31d22173c02c4089805e3b9474f80571d8600cc03485a90a161ddc28792f91dee051473d84c909362d22034c0011cfa0c0417a87771d6626f41c98395037a3b4476e936b03f63bac0f48ace80ab00cc0178ee500ae3b0c74f850b0a1e01542e984a90f1601a474882af0b9e130402c817680ab00cc0178ee500ae3b0c74f850b0a1e3bdc2e58055011212fc2648e9100b205340a2d2df1c5a0e7c768937f2801016602b8ec300be00cc0178ee51d3e000473e8777037a38b44de8029073e16a423b8ed1110239bc72681e700b21f6434981750b92081477886af0d2101660008e7d0ef21dd4a7181451dea09841b540559dee0154019802f1dca015c7618e9f00b239ec06c8edd02f206f471689bd021211e20bcce9f00ae3b0c0178ee50066015477b805901b23b7417d82ff168a1c1c58182bf0bae05dea55814c81b339ec77b82fb05fe0e8c3ad8e2d1d220afc0de82991605016602a8033005e3b9402b8ec31d3e47c47488059168a1c1c94487e70fb6036476e83a30c2638b206cc033005e3b9402b8ec31d3e03640a6d2611379036600080d91cf901660178ee500ae3b0c74f80011cfa0c0417a82ff037a38b44de83a3073e16a476e8ed108ea11dc4408ef51cde0a3c72681f904c6079c5c04055806600bc77280571d863a7c0008e7d091a015474880691dee124438980591dba4a240de87e7137a1f6c06cc47508ee3bd4a718e6e80d31de43bb85d30e6d016602b8ec300660ddc3828b3a80ab12348f88749031100ce0178ee500ae3b0c74f87770066123409880551d2206cc3a48b291fb22c9202ac0111d3e015c761802f1dca00cc098877b0ef21ddc02a8ef10ba20164034858d01b2286a098c7570ec23bdc2488edc81b312343bc87770e6e3f6450740698ba2000473e877b0b5216943048eb31cca3baa02cc011005e3b9402a8ef10ba200cc24680571d86000473e877b0ef21ddc4708b290b1a163c2d48eb3112e1f9c94482930e261d0477b405580aa19940b5830105f6016202ac0110cca05ac0178ee500ae3b0c3bd83010ef20bec3bb821d04163a9c4a38c430cce074461e4033805e3b9402b8ec31d3e00cc02a8ef10b8e01a441687eb01124d3474840898a16143c8f884c909821d6425440698ada0e0c748805d23e239ea02ac011006600bc77280571d863a7c0008e7d0ef61de4285850f0ba2015447092690b1a3bd42c785a91d66537c7378897105215b474891f12eb213240a684a880ab17443bd8777036606f47488e2d0b9e017c2b6882d0fd605d410280d30d1a1abc7684033805e3b9402b8ec31d3e2c7c0d981bd1d2238b42e7805f0ada20b43f581750b923bc406982371da21abc6c4402f80ae3b0c1ab8e9f000239f4098850b0eee143c2cb802f1dba0e840198ef100aa3bdc25f84910e8e363c6c58203163e0dfc16586670cda582c67940559d3e000473e80550336069c74888271c5901560198ef100ae3b0c0178edd1d3e01542548e9100ae3b0c0198ef1005e3b741d080011cfa165ca5f4055874217040008e7d0b2e1d0c3a985fb1dea221444187db242e538c23e92bd1cde39ec73180d9055e01a43f281071d22123441394bb1c5900ce02b8ec3005e3b741d085c11d3e000473e87790a161ddc28780331d22177402a88b1055a209c3a987411c5a3bd424681a7297649ec43f405580221dec02b8ec3005e3b740198e910bba04ec1d085e70a16143c77b84bf09221d1c6c586e10ec500ce1d080011cfa165c0cd805f00663bdca5b927b250d00ce02f80011cfa066c1d085c10b2e17647f08743285205dc4418293242e17fa017c0571d86000473e85970bce3a7c3bc8777040600bc3ac84a91d2200cc7168055072e0e747598ed129623bac3528089230e0a4c94487e70fb61d7a044c0011cfa3bac0f4830105ea07ec74882fb1de2087435a820b16dd015674f802f0eb212a47488203000239f42cb80571d863f842ec94bf1de100ce74f802f0eb212a4748820300ae3b0c2e080011cfa165c01483a51fc215c42ec8ef125b63b440199361297500ce0008e7d0ef61dd4414882b0fb62224433831703be1a5c34c865f1dd500be10180571d8617040008e7d1dee00bc7168029074a00cc73d8871105220ac3ed888910ce090418b403380ae3b0c0178e2d074a000473e80291dee080c2e085970bce0d5c09887750eee00cc748805524aa0c5c53481790d2e0a4c04492891f863bac3f387eb0e0a1c043ed856f1b4218bc4334055874a01542e088830d26485c20794bb241a123406092911cc505e602b8ec3074a000473e80290b82165c3bb817907b61c241b394bb243248521edcfc30e0a33f21b3c1df0bce29a43a183a5000239f401485c10b2e0d5c09887750e121c0ca5d882910561f6c4118889029618bc18b82611dd61a5c8e341798eea1ddc6d0870719f502260008e7d0ef61dd4b5b81df08ea4d14759403380ae3b0c74f82ab00220e942e080011cfa165c2f387790066495418b8a690d421a9477892271dd500ce1d280011cfa033c72680290b82221444187db242e219ca5d81df03d212340698eeb287654941fd8ed0805f3bdc1018e9f011200bc0d8808a805f015c7618e9100be018c74f8203000239f42cb877b06020bd41ed88991de200cc75981791da2) (q (ReplayFast.packedGroup 6 0x267e4cf89e70b02003c00b858b0e7227c43838feb0ac63f8c0428f08936315042c0813d0b1604fc1a4830304f2453439e879e935b1ddc1a4826e935723f448a88d305ad23f648a82c311fa234c4b48903001e008400e80b301e2029c0758fae91fb2454161834111f926762188e6691fb234c09d813d2c3608d411e821d11fa19943428913060e24d44cbc53b2d65263e11e8928931712d42744925a3b2523247cc34d27fe1d3a11ac96113c60904481422d845a23e44a1823f12b108b61168903046a2492116c229045a278a469c33b11a50836106820b20090ffe23383fe91a700bc46948f78e0e26fa46dc5212d76532a469d1810636003c010801d0166262c07888f7131e234c46d80eb06a23e9a4c7c98b027604e41a881be91ef008400780f1027604e411d88f71495262e00780170109261e09e813f063a0c0a4bec65b064a5a8a4bcc33b063e46024b6c31d001e04f409c801d29b65a8a4b2c13b002e008409f957b020d258611e82491249255e9e596e690ff04ac43f49158276003c00b813927c521fe43f895712d224544ca830d0a461c9c4b3832b0f564e2a4abc87f122a003c0108957060e1c9c07888df0a4659fc3688961156a5b0c4e149618a4659fc36883070e9226fc075824d04d21fd44aec80f0175255e43f845b0a4624544f6831309ca003c010872701e2267c24280eb049a1b44b6088ec929f1c4c8a8487f922a005c010854110fe27b4273894b156a4584939893f04922a724a5c9390175251e04281c292730cbc406880f22921f3caea8a372a1e29549fe8a9c90ff24e4010800f01e203ac43f84e713ae411c26a89c890ff15043a4887f09ce251c3a482491545251e53b8581001e005c00e950f016a28f48e08a5b010a286c054807d2e0d21fe29093e50f9e203c00b80212a724e848b0887f1ca226ba49fc017003a540c063487f81d6160400b90350eb2470443f49398042005c00e896912fe24fc08389671272266493980c72a062516124898a927304e4389823d127223f249fc13b027e04e41a09539133208f447e89390dfe093c12188da927314e4a0e8931a7962312393c13b027e0d040828727057d24b629184e70ac9249e493892d207a0eac81b492d87320e7c81c49279e523c9c1c98f2a922b139c010800f01e224542bc800f0dd60dcc24349158a4e15042b294070dd60fd42434911801e007405984f72cc9242e18895b091ff04fc09c86f305111dce03e877291f724a447e86d9125d23de07588fc91a7029c46948f38e3a1c5c1bf94068c5318f447987a109fe14248d982f30c5123ce17782f92366140c314447b8a1611ea3adc72f0eb5109e21393f091c705ec8f348e1ae423be478b80cf1f392366223843117a5233616f8e3e89530884254821a91731c542cd48b192b63d7a452c2212d6216da44cc013001202d244bc21511d9224e28f80a92e51222671b94ec910714dc216888186ee107243fd02b208e124c82048738886154a438c07d0231219e268854e8337066c3cf482d88c603f4261482b8e5e1ca40c4482789a2541a411c37707751fae19787e9a7f61f968a080ba8fbb55dc0069212877b126c1de47b38616395c05d47ab8f9e452c9e8478b81ca5d5a3afc485297a12021eeca6307b91d6e2a1879a8e930cbc3a3c3070a4256c2392c5270a7a1594a0386eb229a15dc02494b28e071f3c8a588ed22be1dfa380c53f0a4e1e7c0cd87a083331b64ba040298052066402994d125ad07c60f881f506051bbe3c484ff0f3e460426346e5833a1722370c28d26762a020cdc5d92366187c0cd468d8e42544232fc06d23b5192ea06940705e20bbc8fc879d0d020dfa31cc53d23990a0e02181f30506519231ac73d262e1cda04bc621012e0f42008c0112c7d18ce008956a8c5f0044ae34613802255822ffc0110dc117ee00896aa8bdb004446645c78022552a2ddc0110ddd16de008958e8b1b0044ac445898022561a2b7c011264915b600894e88a2300449b8450b8022551a282c01128411366008950a898f004445244a9802252e223ec011283d11e600894cc881f0044a9543db80221c921c1c01129210dfe008948486d70044325436780221b9218bc0112809098e00884c68407004491b41d1802248aa0d3c011240d066e00891fc831300442c64025802200920bcc1b92af105de0df861482eb47642bd83d0829b1f8c0049300828b146429a87b282632ff41158b7a81b303640988b7d0c622e12098c6390c6632ba06cccb3171218d466b40898a66544a034c063256101662dd8ec71c460e7c75c40578a425ca202ac00106020bd40fc92ab0b6d00ce019805518ba199c63140558cf219ac6fa40339ba6313c3348dcc805f00bc7728e9f00aa00cc2c48195000239f4282850f032e3a442eb9269091101560198195005e3b9474f80011cfa015ca5585d700a9015e00880571d8600bc7728033032a3a7c2d492f91dee162473780011cfa1dec3bc850b0a1e3b7425f849100b227fc2c685d71d220664716803f057a042c73d40599dba00cc02b8ec3000239f43ad8055832e3a42019c02f1dca015c7618e9f0a16143c01980550eae1d8409884bf1dba03641d183951c5a3acc0de92de80ab00cc0178ee500ae3b0c74f850b0eee143c02a806900b23b741d1839b1c5a3b440de9303253e185c5ad84d90892) (ReplayFast.packedGroup 6 0x8fc4d489eb136909e6185832b2bf61e2c4de422d845a09e40974229845a04bc2bc800f0042162c2f88017002208a200bc22d002204bc09f81390c2209e400b828701ca09fc185813d02720d3440787cf023602840fc427f8c220c2c497834d101e1f3c4d84017825e0044116827902760bbc00b955f137d09e62bc800f0042162c2f84017845a2aa40978611002214f41858581002e57ec40887c908b6476450a93f7097e137c07986ff11f2045c1d290bc845b004443f88ff0642243c43f801111fe0c84177812f0272518c11687e9126908b6097801110fe23fc17783210f5a0d2c29e9463047208b4409950f11c900462c380110dfe04bc13c827e8b0f04bc2bc800f0042162c2f8812f00221bfc30993a10b0d184e30986ff11ee1bf608292288b0f04f409c8ab50a4208f449a832124521c7c18785872e5109e643f82c510fe148418585230de659fc3d580e5101e1ecc46f95fb1385004609782790dfa0ca4008853d08b6130c3cf871f86560cbc08289c28dfb0c2c1a689bd101e1b443e7891511d909e6008812f0af2003c010858b04fe184413c85f08c230cbc1958ab5133e26fa154c6d1122909e629e845b0a460c2c1a6813d05521ddc4d683490a2609bc13c9714855314f449c8ab484ff0c2c43f82c505a226fc478832b069a21fc097853d10221f2422d86f3229a130c07280f32ce50046097827f10fe0b4438f8753055223c4008824515390046097853d00210aa629e82a90023543c00842a985522a8c12288f48b0f18acacb42a9935e09dc8a6427f825e003c010827f055218440788277135a161a308c53d0af2162c8a686fd04f226b44a58ab4855304bc2bc800f0042162c15485f18dfa03c48a642a9855218444d642a98b02162c39c82a9058617c4309c9af0c2309dc13c914c8be316042bc8611001e04f400b801d155e23d4551823d0be224d477283210c25161e55a80bb101a4524a0e853b14a909fe097853d0af2162ca87827f0dfa004213fc12f0a7a543c13f80118b0e16042bc858b0a4600442bb427f8a7a543c2c385810af2162c13f852308b6004424146338a420c2c09c834d137a0c3cb94880f03d64f2c47d422986422422097c12f045226b431992d1123224f41908944927b04bc114863325a2258448cc9e12c3626b42908139064224f4196972920520c3a319c12f0c6624644f0823312bd24661248a968c6704bc319853f2872005c010893f020e49ca319c12f0692162c1a5887f0eee15e42c0813f0c6608d2114c229132a003c01080f101d628540078017010a01f47984229825e08a419089ac845304bc114892e91c70b0c4714229847e08a454e89e112c508b609d813d045a20e410e478b8da2203c3c5828c921304fc09c81ed8512170c143412f825e21fc2c0858b03da1d04162890910fe23fc19088fc921321fc47f83210272243c3f4c32f061614844b241ed825e21fc0f682d10042005c3f48107027604e44848321123226fc5388ab511e21c4c07c904f032e414248cc87f135e246453b49af865e26ba48cc9c311ea03e448c807b2785246609f813901ca1bcc1474909825e21fc3f4891911fa0cbc185834d101a452448449af861604fc09c8521137a56143d941ed825e21fc3f4830b027223fc19081ed14e226bc53b8521065625964de8ba70f6507b60f688fc91a303e482b41ed865e0c2c09c834d101a203c8a487cf27a626fc480830f29ee07b483d47e982760b144b2412f861604bc4dd89db065e1fa44688aa914d614e43a480bb061e26f4406859922921e5ca0e861b0e1e1c2caa6496592ca0aea3f4c9db065e27c43f48a7093e3276c197830b027e04e429087eb137a1ecc36886d901ca25fc1478321123308f448c49db8b16160439b8ab514ee2abc290813d027208f449a89f10f9e452ca7b94cb1032028431589db133127c6185813b027e1f1c407834d06520adc15f80f325a2135c08b899900f60b0c47a49bb861604fc09c89bb156a270c557832b024626f440786d10db21f3c4cc88ed01ca0a3c190952d126926ee19780bb101a45244dd93fb135e4f6452249bb94d64f4c4dd48f791ee2aa24f5c53f2a1d278629f945c93b70c8410049d381023d724e7c30d2a861dfa4e4c7cf2925093e09d813f0686093a4e0c5192be526f68aa834c93731374a4149b389ae1c243a549ab9f0e41a40849046933f0d0409d813f020a4b2248dc52d1235263e29e84e10ac92456072914c8f331e643e34813922a234c40982d110fe04b2484d3d3121124a609d800f002e04e4306894691fb08f449a4813922a23f44d5899f102609dc4c780e5135a08f449449b1814e046a494c901126a0cac1858707069a1ecc40684eb2bc5204e4d5813f0272204c19189138df20a3a409c99f1026243e11e892e9027267c47e8813121308f4480482388921af2409c99f061a57ec4098833101e452c195892911a604b411e800f003a02cc187889310ee18ac48786d115024534484891306ca246403e842d104524a6469812d0a46132c4cf85810af204ec0078017027202140e1860f125214f422d84832a1e0dca494c23d1252135c48c49ad8eee0d248c0499f922a26ac47e88d313ce267c26f89c8933f234cac589dd1206003c09e801d136202cc05389ad133d26c6469958b13ba240c007801d0166029c4cf87771361))) (q (ReplayFast.packedGroup 6 0x4514a978361035a02b446a499986e6136209bc38927d204da4cac5230aca141c37594072e924ed424249918a3e242a4c7cf8721de4bcc88346dd8bbe0e321ecc5410a460f642b284210db9205603e8f7287b313341ec881514390f66291898f0a7e1ddc1e9835506ae02f44c8867d21c2158c23391010a260f449c6800b1fb647441ec910c9323497c9d0498f8492205450541378d0204da1ddc35506ae01f41dd481588721b72405c80b102925b6072896c930f0d1c380498389ae215e197835b06ae14e4382885727f525fe129961092fb4ff4423897092f31484197830d0ede0d6c1ac8539106e20341a64977865e0c343d982a913790f9641e83e492e314ec1ab83590cce51fa4b6c6f922991b761aa83592baa147c36e4969a4f20f7a4b3ce531389259631894ca92c715149fb4961863648b2014c2990051257e2db812892b7074c178825903f645fc021802492b3094c72e44ef925213bc20a49538a5a46bc9de46ab8a3a1aaa4a5c31d2d0d25169f295f722a1250e1ac835b1009250618380eb2c8a046a49fc319237d24f6293878c9273085c04a95a8920700dc4814935867e0b1ca2d492f866e491ca2f817b05fa1bfcb57821c92530cd421886791165246632991a68a5b145c3554139867a0c7c2968138892b12542489052922b024464f4911888e51da487d05320ae124482a48db8b2e06942fb400f801e236a432c00f10c9192e007864a8273003c09c413b801e04ea09ec00f027911ee007847a9057003c4154701801e1c0221bc00f086d00c600780309213003c6b145ff801e17fa2fdc00f0bf517b600785ec8b8f003c2e345bb801e16ea2dbc00f0b6d15b6007856c849f003c127450b801e142a282c00f0a090a8e00782a2898f003c263447d801e11f223cc00f08f1103e007840e87b7003c1ed4383801e0e0a1bfc00f06fd0dae007836a86cf003c1b34317801e0c5a131c00f04c521ee007887a834f003c0d34189801e0622012c00f0049240e9cc85a326a1240602d928a8347068c7a748ff833a3d1247ec53d09ca543a47dc6d9212523de28c857e91eb111c91748f386424c5a478c45b09c2130a475c345046923960a9951c88ab116c271927508aa130246ec7152e3117ce35d861f0d7901fe2f9807f077d18be0ac862e91b7031406180250bf63ec2469c60d1157071401e81c090ff0964a26407380e64bba432c52b0dd6501c324863d0f121d8c17886012472062241cd0312dd120d628e83c309f920b62a0950e9027116ca4d47e98a321b6445588188f1714ac3a9c5a70b4a1e12399c27d26b51c9e0068009020d1c8657c8b51169208a611494928e3f14cc2988b368dcb23bc89e464b91e61bac3254639a06604247ab4633867e0bf412d84a88c3b26b4ab841f1800207c2209c51f082518461d1895a8b030ea443241af800206ba2bcc523131d014e02986e48aef138431c456f8a8a20b2288c31d2c71006619b801889b3148c2bb413f85f204fa04bc3f3012d0c9e32395448547547c26c4275867e0a8a136c00104d9094629b861c849f0b14288420d8b4a4f820cdc00104e9024e1928092827f0c042b7413d8a8620ac3cf413b863e0cf409cc19b2401005e19e9462802355042a7400f864e003c008824f002d00761069025041242c200bc01712c625b411b8a9c802f04f409c831d03f20284adf96a28023003c193813d02720074b5181fd228a0c9405080170022250c4f6852129ee1f5c45f881913ce15e411789e312522372008c017014208cc008813912c6254c308852129ee25043eb813f117e20644af401d801e0c9c00e813b046615e44ac42358eea094209dc6510c65008605495ba803b18ac00e80a1049e56ec4f6401d8c560c9c09e813903f20c9419089ed11b625a2007c71f064e003c09e80210272007411a813b13da4f2c43585810fae22fca6588770c561b440fe9145016a25a407892d113ce14a443f967f13ba209c4eb45818a4204f409c94f727ca02848b58968827704ec2cd858112da1ddc41c42358eea160411a471f8e3e0c9a11ac13904691c7e1a581390e3e08d61928e6d04691c7e1a58633802204b2309c3470605184618589568bf314ec44445f18a3e5ca22c5c197034a42ba2c3c5f9032e068c7a345818672261a127c775064e0c948c0824f068a16042bc89e3046625622c0c327064a04f409c8651122208022bcc249046e250a266c32f11250c9e40988d32cc6090c11d8902856f149c2b2427f814e5bc211ac00f003a09fc11a897d016909fe09e813904fe08d419281f884ff04f409c831f03f2234a127c77512f1005e00b8968845b03ac44b413f802e1c9c09f8749292629dc114c7cf10d6209a09fc7270682005c1a5813b027e1c844d6824f057e0c9c079822910ea08b413cc9c9101d08b628d830b02720d3417293cb0f8e03ac41396ed0222068c47542298fae524a00bc011069604e44c18995002e08a443588750f7602ec4cc89ad27960c9a114c229104e1c9c4bf422992ce0c2cafd880f102a20d409789770a521eac4b8897f099a541a097c32b1125005e4ca801712ce0cac3194017932200444c18995069604e426e93491332267c4bf89ad2a0e0c9c9e5886a802304bc270812f0022005c114822d027604fc09c87e9121209e417782b70e6623f213cc1390fd209e448089c30f5a) (q (ReplayFast.packedGroup 6 0x1dc429a84fc85ef47041c8806d24e50a163ba969d29fa0c8c376850109fe192431e86ef098e0bdc367879b0d020dfa056c937015a546c1f287d284ff1c8c38c8188827709fc42289df02762a443b8835b06b2127454585210e92261414284a68c9707642fd449d84fe21144ef813b152202ec13f849d1456203440891490f9223c44c280eb120a29fcb9f864b1505241613f813b1522211448289de91e309fc24e8a2b108a277c09d8a9127de193c495449d8a3e1272424c2c12cf1211613f813b15221274290851f151628ac837973b150629fc048898501d629244b888450f92192e3b98a04893b09fc1ac835b02762a443b8849d106e1f3413f8976893b09fc09d88f115210a164788836827709fc1428a8b02762a0c3258a7f20de277ca068325047e247a09dc27f050a2a2c295849d0276277a24ec27f149225544c2827f1092298426b89690a6e0d6c1ab83591146213c24f80f324e6127405f86ff2aa2107a4b4c0eb06161f143e68119019e046a4aac27f050a218c54546298cfa18a2424c27f050a2a2c2a187ff0259129e18c852104fe1f3440688b52d5a0d343c080a1065a07ac31584a712a90a1613f828513be151c03c945d12d1129e9ab891e850b09fc1428a83002e298405e93a10cca1bfc52485210ede0d6c1ab83590a6e212425387b701e6569420f44a78a421dbc1ad835706b2129a142c27f12f21b641424979ab4e09fc2908977a7ca0a124b5c545070604a24b4c23312a910ee18081d703aa4eea1eec35506b2145c21d83dd2a29101eba58406929b49cc4b1806d013616dc063494994a2134400b8a46925729fc482d5f1149123c629d8a488eb71a043ad489d9056150c22d83490706553c094939d099121ee2998a5690bf0cac008483194e6005c4f7482f8a66297225ec27f025912d69d084b5097a441a09dc5470275202e223843114991ffe295813a8f33151c09c44198d0a5b521c5c9cb141627dcb9d8a16850b2614048827f84fe0e2c09589f30a7e0a144ec89cb06921ffc4e843bb81d6249a13fc12b04fe1dc4142838b139627a44ec853907761e644e643bb850a0e2c4ec853909ce272c3b8835b06b21504a8789e5083227bc29088051062135422283ba883315042738523050a0e2c4ec89cb281a159417789d10842106213fc38b06b60d5c417885f0a721c1409589cb101627342698521093a27bc42891ab0f9e231c13f89e52306274213fc38b2bb24fb44318305120a09fc4b5485f850a0e2c09589d890ab0394729482f8a3e04ac405c2850716272c4ec84d30ee20d6c1ab83590a721c1442f4799887221ea142c4e1071604ac40589f30a46389c095838b0f32273440589f3050a113a3ccc12b0716202c4f989eb13ca149444e89cb0a7a0d5422d807d11be0d244f485ef09be1e6442a882f25e202f244ec12b0716202c4f989cb113a27344f589e50856274244ec12b071610e44e5480b871604ac4e5880b139a10e4095838b101627341c5877110f614ec4e8487b8a3e21ea405c38b025614f4405950f13c9202e1c5812b13a204ac1c5853b12e2199c40587b71342232408287910dfe48a243dc35506b60d64054896890b30d541ac889c90af0f340c4482f9c424e0c7b1480b866625f23ccc35506ae440c86e85a907b358f4307438b84920e2a154d14b0f9e23b4154887687170e2c3cc835b06ae0d6450583d9099613845008857143a4e844f080bd13f61bfc4a486650a6e12740609481083d0f661c58a0b0f320e2c1ec89f713d628744c18a010a7a543a1c5c79909be150442c87990e860e2c216880b11e2138441785ef10f520be2168aa512ee299a1c5c54107b20e2c417894d1256202e05d880b077525361ec89e113d608cc4a6492b947e01f42248854905f148c21085648717216421684e10a8221643cc83d90716289c42b882e871713842b1854106ae24ac233910107160e248ed85db0baa01b4359812905f60ff2495c35521d521ee2b1887a90b31e6426f807d10b21e6403e83d914420d541ab84e1148e260c52e93a127d243847b883712d2123c603e885891ab14f4478487b86aa0d5c88090eb2586446a3ccc3d910f61e642738a32905f20bc1a48a3e8f3321ec27387988fff10b441747998ffe21ec2658a1111aa2aac9f695d912560c1419180a7132603ac03e87990231235646a8a6d142215044bc8a51156210b44bbc5370692106246ac4e110f71ffc1ec854110f6543c519487b8a820f64a87887b144e237c51f872511aa28e243dc3d90a82543c4fb807d09aa21661aa8357131d21561aa835710f51ffe12487fe905f14dc20c47ff9532139c50587ff085a29323ffc855154a0f6451785251416293429d85410aca1ffc4db83410832204c533441986b60d5c1ac84d5077620bc451884f08325a5c24f47ff865e1dc4505835b06ae216453384d501f2127c38987fe90b30f64517852508b6216454f88d58a4225da42cc7752332501a3ffc85110b2250c3ff852122a22a7c8ac898c90ab0f64517852514160d6c1ab8e27084229349d088df0dfe299c26a8537093a0eec419885490f73dcc87c92f321c50d861c491db0ae200241b94285a7421cbc05e867d0e5206241a4853f28ba482c44a877707a6148c22d851323f6002c00d809d2d220a14241887b22990a1629186af0d5a0f4c078826f050a) (ReplayFast.packedGroup 6 0x1cf435f86c91116313c47b886b0f9e4f2c89c827b188e13a48fb488b91e2222c2188928911702b426e943d0dae154c434886b10da228c3e7914b0f6a44e4a6594af125214cc060841b083a0f1c2e0863b11161e9411788e8925308bc59b48f1845e2d1242cc547240219f404c81dd24e61e0ca1d4635aade18d225ac22b17bd073e05e854721aa1c74a9c92090eee073c25a88492a4e510c42c487b96562bbc12696ed0bfe0dbc0a085b890b30ceca6992970c4e189440c831d106356dc90e80db04bd20665e78bc311ee21ac3e794f7014207ba25acc5d04562f74467822f1685073e2a390d50e3a48242b68607039e1084218843d1b460dac35e41cf8a320cec41f81cf1806313c299892109b630e20e7c33b2a72225441f856d0c0e151c86a871d2412073c18e84b505a60714b3a803d2d21073e18c871d0dfe14643b79687096a11f440c853310620cc442c9493049a1f340e796ec90b308bc577483198fe248426d8cf2903332dc6868831166d0f2e29788590796206463182371be9206638085350a3221ec40c831d1256154443588f109ba520c49485f50d46305a494c7ef1a3523c66f885f518bd0f2e28c83cb18c637e447888f71ba523c69688ccb063221ac3e7914b2a5a53dc3c08be3014218acaf688f087970f2c218843d1006313c23880ad066a0c640ef85350d2e1464b98854f2806051443586750cde452c3bf85990d824abc4458a430f4922ce26e947a900714d45e7847128f50f2e29a85190aa221ac3e783cb2926300c4948cb68797146429a855110d6452c3e789430796317c476887709ba520c07286d11ca6305a1e5c1df0a3214d42a8886b22961f3c43491490d2e1dbc19a892911661e54337913929ee23b443b94cb0146039c2cc86c10c76222c1e58803106d250e29a894328ee2daa4a1c5190a6a24a4a3b8bce926f111c21e8dae8e03111c380492b8a32247c417cccb11de20ba48fc5350aa221ac3e789050bea24aa482d4931989216642c88490676252c482891f088630e41178b1e9257524c601491f8a3214d42a8886b0f9e44e48a587cf279653dc476949310ee532cb6b80a101ca159c655490598c623c61178b48903320642238bdc90f71e6c29a95271be92166424885910f6110c5da822b187121ee29a85190aa221ac3e7952d29262e0242ccc6304562f8a422c7cf22964fd4a7b95af299520be28c88f70aa214d46e9481997c62dac2fa8bdc8a5f20642978df3088e211442c8df7105e197466448598a5e37cc2238dd10a662124664851b1242136c6c64849867620fa422c8190a5e37cc11b8c608a5f151c19d945d1ba214bc630853308620c7428d8353108a37dc26e892119920b341178b46908b0cec2a3945d18c24e8437f95392d0e20fc68f8b47199220c612694932bee4fca417d679059a091c5a34819903220c46fd85350a3620bc5568cc8906310c46e8482f8a36226c6fb84dd2906212468f4819903237ea277c43109dd2066630851b12523742409c23d29dd202e8c4921a8f3723d4a3b870188863622376d18910d51b3e12993f48a5f31841158be0897b317c40c8c02896b08ac1178ac487cb11f44ad438b864a1c020f6c321029e094c0f64107901e394206fc4e72a1d01be06f806f020d0d6e295809286b3028431591e886af10bc33396fa86ab0b34b1c42f7861a4f3c8a095fa85cf14843e688b51176532a100c1d304010b8e2ef82f682770284b9440ad897a0e2c09d82e3015a136c50e40ad815a1bb409d851b0ede0b9c299894305d721ac47b42e785c604ec26e894885c704ec28d835b06b202b4376876f265214cc1c58a5d015a1bb409d851b06b60d643b793290a660b8c298852f06aa0d5c5108a4705d6202c2a9886f1066526417342eb8a521ddc22d8513079e0f3419e835506ae517425a813d02520dbc063806d21c10b9e09d853313f50b8e09d851b087a2162056c13b0a360d6c1ac879b015a0f943ff852f265102b63cd838b027641bc55882e70a8a116c417852b07161dd409d851b06b60d642a793292a2621ac171899b0f9e047c9f786f901ca02b424483fd147d0b9e1c5906f156204ec28d835b06b21b3c53c854f2652544c434886b05ce0b8c175899b0ff61f3c08f86f92d1a03944b3479b871604ec83786ef09ba2ac2377c5470ffd1bb61a5838b02762adc37784dd09a21bb2377c13b10f604ec28d854f10de20cc1aa83572932285a376c83115551a6e2a182ef0f42525c09e43dd8a86116c29587750f0a46cc37a82ef027a52543d040ad871604ec31580ad07ba2a921f2c52b06aa5a0c75884751db50e2e09d85350a360d6c1ac87712652137426d8a110276146c1ad83590ee214d499484db291e21ac41384cb07160ccc500881313490e2e09d851b06b60d643b885352652136c376948f10d6154440388bd118a1e5c1c58a0b20de1a6ca658a1687171bbc1ad83590276523c46285350f2a1bfc28d87712652136c376834b100e22f434b83e50da221dc1c546ef86b60d6409d948f10d614b21f2c13b0a360d6c1ac87710a6a4ca426d83e50fae4f9437684cb0ece0b3c4b946ed827614d428d835b06b21dc499486ed09b6272a376c13b06b60d64a47895c8d9f04ec298853514f102b609d851b06aa0d6431586510159129e29581a70f0912763798e5287cb04ec28d835b06b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313c329844913d64e8426586ff01ae317c968974118061b44ae98c392d2201f4b49480b849231723d7c50b274112f600181a5097a202c3e9883d105e08cc62780ab16d502b605687ae906b02b44254819815a216a3fcc0ad1099001e05680068f4f02b43d344bd903220bc29095d501521f4c3eb883d117e08cc627942b0c5621dc25e82430da21fe456d4819903220be1198c4690331484aea80a90fa61f3c3eb883d101e22fc1198c4f285618ac40c8c630e9221dc60182430da253e456d48198d1a394460b47ed83aa17ea3d2c2f71a011c7e3838d0c8d871c7c0014637847a2f72001c15500050a5e18e86530a22074c14b86b90d7a07ec34181b90b561852318d71f256116362f7874e8a5f042c89244b5863a455a14bc89b06720c7432981d31232252cb8186bc82ab04ac0d24003834a16342a086311ac2000c2928449052e357425a8d510a5e30a43168ba52a5a029ca6387cd0fa645243e193d919ce34e41a2807d085a035411d81e9017e2c3c843812927620554325462d868a194c19081d32a3e4d5cab78a03016211e4ad688a48a5f4f9c11588c5174a1f3c32994f70142102c69c8415878210b420a42978006035e2a080de800718c46b08d471aa202b489c87d7117e21dc36880a92b7618b431b87d10f921f4c41e87cd1146452429089d50ede14ec21483c3106a14bc1ef84570d8621343d2836510361fb429184810006039c06b84cb052e4b623fcc3212a66053c077923e8c6327846148d51018218c46a384491a7201f42168f7d203222bc97196908c63030489c80a908521f4c3e180d500fa34e22c6cd5b034a1fe46a883450a8218c46a39527174a163405080b1015e53dcadd87cd0c56452440c8d612da2339c2fd82470252280c5879293001e12d240cd4f70fa21f24add862b2a4e2e941a286311a8e1ddc0ed88191aba12d4ad685b724e603ccaae8d3890334e8426390311a725a4403e86a51f1116360d28d5b0ff216346b09527174a354421986311a8e34e4017807d105e357425a84df25262064673873b2d12448a417d527174a074c6a88521048e2c3c8b68c9127ca1f348a496d12306339c37f82cb24891636a938ba50c62351c2c680bd2742091c34384c72bd62c3a2c6d527174a074c3188d47096a0c84a2b858d0cb2567a40cc56322de11023fccd5b046e30a2318c521227202a431887d3107a50ac6a847e981a23e8a3cdc5631f0d1d962b190ee8e3f09241198c5c8e030cc48a8452f8ce61e442e58416834b069409644b59aba4b4464843cb996e2cdc0e7c3210546053c320951c834b06946f681cf00f2540c62d85210632024466193e501d61f343e887fb0fee08ac5ed831d2cbe0f2c6f586d904d2093468c822f058e2d021e5d3a10dfe540c62d833b2a725a1c68c8b41049a4fca0e7c1a500f206946f781cf1bda1dbc29083190122330c9f287d30fae20f445f91751bd60f2c18e81d322ae372c68c824d2dda05040fd81f90c56194c050942b1b590f2e0488cc317b60f2c5ed8091198613ec68c84b504762d0227dd3e50f720ccc12696992dd912d617982f10eca13ea1e5d6c922ae2d043fc8d18839f06946f681cf18b50bae152884727cd073e19d8091198614849f287d7117e45d46f5822b17b6252c1178b40834b14bc0e783cb2a06069425a831d1256462417544b5aa06069438084b50a6623dc3cd886b17ba40743e79443127e46b4476862b0da203944458818834b540c2a387770a320ceca9c90d5241202f438e86870b8e1c0481887e9063a074c467889b0606092c9d3825f2d720694123871f1606510c49f862b10f506965a18cc500f603acb7681a51e591fa62a390d5241202f42e390312a061c0419d87e9096a14cc41f851911ea15444778b808fd31c0428c8dcd17ba14cca9687cf10d608ec2a685bb1686132c169876c8797073c29783cb0fd1202ea9691391785200e5ef87ad1b611fa628c833b100610c46e98dcf0fd214d426e831d1015200e401882f063a462443588f70aa613746e7482f8fd251e45c092d117bd200e18d880303a659e40cd964a900714643f4853328f223dc5f18bdf203a21aca4191ad0f9e2e4c368885511d91fa64018dd28cef14d445943cb879619dc21884431af919de29a889b0a32154443587cf28ee524c8ce8b8087970f2c2188dd28797226c41741cf8a5e073c1e5467186ca01f42f783be84f737c49688cc4839f073c13d892b11ee21ac3e7914b29ee23b489c88772996028407286d10c5619c44748c468ce302b447b886b229621dca6585990c561f3ca7b80a122721fa40ef89430cd619c433b8df114ca4abc36991429287030447b8869114610c4299841b078208dc0f78dae925737346e784472e7a510c4358da312531f3c8a58921a9ee23b443b94cb11e3028407286d10c5623a60f7888b89d25c523f4c4b50a6610c411580c111ee2f7443494430cd624fc451862b08360f0440c44b59b9a549c5e7427b839e151c3bb92010cfa4e8433286810dfe09ec25a8c030d7e317a25ac3190a3212d43f492d1196e14cc21880c111ee2224434886b1956228c3e786530a52106ca7b83c1014224241b7840c8fd3373c6638533086211c449044b5896a4b441158b808d7f13743f4427ba7421bfc2a392010d02199434b81cf06760c6c31a885903be597c3c19263059a) (ReplayFast.packedGroup 6 0x56dc0c441e38c12078a4e6c24d22f1272e1dc83ad1ec1271622d84e32639270e2a1945c937f194c19386b50c0206224ddc5012a611bc637886070ed926de0eb8188936b00e491f463f83ae18fa4d7c45b097e01c493a49ad849208cc1218ade935313746e349a586560cb460a49a18cca31aa4cfc45b09c6526a4cdc9170e45265e05889048e47138c91485ff89c61c8c2ff499386e202c4204498f8c021abcabf48eb83a623aa4c6c0432475241648280af0049261ea69929703ae07fa309c77703a6184a4c2c7290eee261412f95b7105526162b885750ae6097c90845a38b9a168c0144983888e110c90f40f58c4a03d24bfc07b161125f6a6987a0806b111c01a4979849208cc63648c391860afa4bbc2c512fd0afe12982be92e719643238188920b2414012497189c6258a4b4c0cd01923f924b3c243045e30ca139c00104e5257ea36858114fa436a4abc1091ef9255622184311b092546218843d1b5525261a2895e9287433c82c810d1eb9130e23084c2926f111c2188de0925705d4289491fa1723d741cc90c0922f525c19345ff88b617fc13f836f27b92416101907e91d3110c218843d1add229642d84c8911f0424821485ba39e4e748cb44638036118c9dd48198ca245fa3a9c1d303f11b8e63984ef1bc50d6e10183028347068c83b417d82aa05f49ed809682fb20e42a4815509ee05f404b831f0eea0d6c40c86e3252658143a946e390720d6c0aa84f70a92218c371481986b6055441c88631031212e92591c886b70d6c0aa483982aa41bc04b48199032111c6fa8cc51c2637c23a9c753107221ac3e7884b0cba24141238aee9097524c66346e382fa1d4c41c88690dc645246d893cd1a01206628d891f0ea737e432e8cca8e9b154c26e8df88dc721a443591490f9e4ef44258cca854f0a9c207847904390d3e1a782cd272d1aae0849034879701ec562417d82fa24dc6f4409782aa04b429380970796193c3c2844927da1aac35e86b90ea61b5e3718478834f5764293864f0f0a0bcc92b863f0d02069a1e5c3cb02aa04b404b93ed035e1d3411e8be30dae2f0a3a6d3ed035e149c6a38ba51aa20c5428f951b0fa61f4441e87f7285618ac0f4878523661b44191874d192118de2148fe48797025c0aa812d27da27843554097812e055427b83ca812f04b40aa80970c6e36bc6e683c3085202a4aea851f0fa620f411983e318ba18ac40c84251be92066293853f28aa1e143448687034d18de1248096887f0c94a0640978796356c0aa812d1a8e18dc42d8d61068a354429d86670ee215042938775064a074c1818d510786147c0548d5b087e206404b8c9106224ef407588890fa202fc06587c923a5025e8b694fb012e18ac289887b88ae4d0a037c06f0435216e28f80a90a4e261c0498305174a354472594ec90ab029c4a0484d81822222425ccc7279a31fa423c4dd04c920e6296855309ba36c2374c6e9017a4e8441ac7170b8d191632b86450311204ea8b8685068e1834a9b879d0e2e11f23a0cd612d12339a336c5e10e810f2e33683ca8d57204c355482fa322097a40cc847161e091c6ad480b85462f8a263c839098d12f62cc84bc8d572dac1198ba48ce744e48d786aa8cdb08f41208d5a87970f2c5d246378c6e202c6144637846608dc6ad44bd906a4aba003c00710310a8e5ef8707172509ee2219476835f02a40538bc282fb111caef4155834a09ec0aa84bd1be611241518c6113c237ec0958d5f047a090c5f08b470616194c0e9832f068a18b46e88cc90a762504b5980a10cca10240fe9331232e05f40d742a384660a8a25ec249054704ac6af415584f605546af8db3034a09241198df318c227842668dfa84f70694151827b097a000c31b823d07a6245c5f1832f0176203440791492296532c43b8bcf0b3214ec9fe8797283a19b433992af0d8220d23fcc07d085a035231bc23d13c20f2e1248bdc854709ec25e8003034a0a8c1e5832f047a224c5e143cb847a2f8a151c9e10c6e549ca218bc284f7069400184bd054609ec3fc833f061a20bc33282490486212c329862d109a1d244cb83ca909b074c6658b4925a24ec4632800f1bf1212e186884a905f5b5441788478492090c5a147f9908e199400181a5097a0a8c13d87f9061a0924425862d0a42242c65b89971995212e6e689971be9211e00181a5097a0a8c13d87f90492090c417830d1a362d0c4ab85211216053c662482f88924b023fcc32f065634823d2c5990c831b7c44f87f8881f1de48f5427b93c2074c207830d04f5103e1a389e10a7e1a349cf94550e2e171c18682490486346c5a1815312ad0a8e25e8003034a20bc4f0834504860a8c207832f065637e45a48d2125a257f4665440f8a42242c1e588470a76224c6558db1165657f43d242a3868a074c12189e105460cbc1958b491a424ec4165817b11a6003a151c52103a6242c4498cab16560c84a8f82a32ade1834320840e908f224c6da482f834a12f4001882f03a60c34423827b8492090c13d8b4311e6053c4ab8d1a908f1a341248daf025e346a417c2491b5e13346fa46d7865e17c225ec003097a08cc11e8b6a8d8714fc06f44bd897a000c0d286c30d2e077c1e9830d0a8208cc4a88c4f105e318c197853b01be317cb5989bd061e19b433986d70da618ee31d8835911e20d2417c2330a42)) (q (ReplayFast.packedGroup 6 0x17cc45083cf018e01b4a4685910d721af428785d902f210c4a55808c8b2314a42c8444bab160c7419d803503720fcc00686ab024a37fc3298a0306a615141e989bf08b614a445083cf018e01b4a46844b0b230fa41f681fd0e664e04244444b8d721af47be8dd5220249b40bc90eb0732112a046c0d31e9e3dc47c58f45011a3d9a225d11d210e164487543f3ab160cec01a85450372001400686ab024a152430b89f108a6260c88d8f7d0a1e116c22583f30e5f1a9488e46ab8a8a04a44178103132d19ae3358e0a88071aac82c43f39da237541f984028d231e7c4c287a08373562c18e9605006a00142a2833b06a658a4348872f0ca6280c35a86b90c12180c0dc89d122c607f2397d58b0a9200d418e9629067600342a2845313061cbc0928dff01e200bc821906711420f3c012806112ad1cbe01a958b0a92114c19d800d0a8a04a4081890501620c9a348c31d2c520cec00685452c0a1cbc34889ff0d8e194c12f8a0318ca56dc181869503aa176c1c1948c8e5f0c7419d800d0a8a58143cf87290e5e225436d898512e656dc632856f2d2218240cf49879bba31b433c8e0a92d3371c89c8e0e880b3e1c0678fec806b00d4045854911d211342024167934e337201ac0352b16152418e833b06a6059c474844d0d7606f420246dd89b6137461f45f392c61b744ef4035ab160c7419d835302ce511c002854908a22a1420285f31bfe0494972923b006917ce2a28a0a880b0f946ea8dff247500d60ca9605037a06c40db80350417447c8338fe52236429c843938f0b7a082ca604035888e10f401a8dc31a0a088e28d89b883a3375493888c082cf0014ac5831d03a237fc202923b0446059c2e8931b2941059eac5800503a237fc20282230d220c74092923b0a8a261c35185f30d5a07fc91f81d702ce15c434a45f38d2217cc2ec8968930f562c18e800503a237fc91d8125080a088c348854501b627fc4b486ad03fe080c036948c92d31a444b485f284470cec2a2831d24161e7c394872f0446490423e867d247e056c2b74405ab16074419d8dff01b60c741a9923b080a01840db820303f110160e88dff2b1648ec18e833b024a0d4c2a280db000a10149d086c724b656dc34a89698bb65232202c31d2c0a17644ff89870e5225a433e83858c1206221adc5cf07090746ac5831d03a24a542e8835b0d46482cb02869503ae10121adc1d10ba24a54002958b063a15241ad86af14021a540eb81fb03fe2814b80833b141f280c18e8e5e940b562c18e81fb03760f92500c31d067a597c33e813d0c12564c16c435b94060c7434882230d1e0cf450081d706a6555450241d1ab420744045800503a2562c111835b141b1ab41f2435bab1600140e885490446113435e4223863a1a443bb833d06a6088c16c81d72b850746ac5831d2c4a0d6c50081d10d5a562c2a2833b141704a408192b1064d15be19e813c86b7562c2a4831d2c52589450289690d8e0c742a2833b001a04a492d81030ade00040a8835a92d30cf433e89690279281618e869108a2150c19e879f11c213d44c24a01863a1a4419e8353044606dc4fd49ffa30e176494049fd872e3c524fdc1d72b3125a644a819e8fd30cdc20743e5ab46034c0668f1e864f25a43f4832684471a44a698222830b06141f283029347061c4d149f989ba371240ac1d3063a20524fbce17288224121f2c25b030e0f924fac1851c2d271e3bb89c693df27bc62a49f38b4a5bca4f8d3692c76523230cc5750c3127be62c9483182927a6ad0960912d526fe2188443163926de80380cb1ea9268e39a82ba8983116c4d184c1010926d66e493bd19bd26be8e8847f0f19268e01f803b09051306031806727ed064e0c984c090ff1f3ca7b40ff81fe21fa4c6c153136d23762ea81c48adf070ca6291ca83a306dc4da81fc833f054c0e14005ab160c7400b800503a6226c19c85112d92455c2a2820f033e1d642b791c51c2e074445cc1290d064e4a2b7c1251149067e18e81d322ae226c19c820f0a8a5b240cf856e902b469c4c681fa8adf151419c8e1711ba04a20cfc1251172130200dc31d13450016271800520de562a002d58b063a0014b12400d8036003406d896a800b562c167819f063a455c2a480050c0e18043ab831d0a8a0cec4e889e8800b0b4c167831d002e15bc2be857108b620542268005137d205635d80058bb61514002456f8be6113432986b50d2a15cc0eb81ff03f602c40b34405ae0607fa0cfd58b063a58942a48453033d0c9e4b49018833f562c00b869105a6022c0cf83270bfe1514391856f135e049448280b111c1067eac582d30116005c4c1831d22ae513c1678815080a067cb6b937b1cc127b63bc89731405067eac582d3063a455ca278a850116005c0cf88148cf73d7433d90ce93d348a44f3d377097d01ae03580610389142699b81f8881b13fc284840c93cb15c498f48b9a73a22e240ac9e509b620524f2cb1b165219cc59349e3829e56448b649df824a48a24eec8992561276e03093668be71aec2f98694905f20bc78f80cf1f4527667c380cb203d20be06580c91e1506767c3819d2159074619c831d238a385c4179191231e4a3c0e8482f8672074cb4f91c5002a20ba0cfc07b1e92067c7ba49d7ac564ad24eac1ff0b6207e2287d0a7033a3df2107c50f041e0c0a4e8c461041e) (q (ReplayFast.packedGroup 6 0x21ac3e7817d02aa10f41e5906f0a6a1cec7fa947705450f2e0be8155063e58141e5808b1e150f2ea8d83ca823b053c4f1811d0519125e3b883c30cce460c20b8497100918ee36889b28abf5a243828cea895f501c43286490c7a0f6a184c5170612209c43587cf2a36277cafc887d17e50c264018df684ab0c241838b7c803f007cac54207a7ca323204ec3210d9a394200fc01f002e18ec002809d129e081c6e18bcd2a4e372418f96c904762cd2103c01f013a253c1038a850a6a146c2a8886b0f9e21a48a4800528ee26f45e089772da22e42103c09d129e00145e394791b4d007e31d894f013a007c25780050a92146c22389a908a2157c299913d10d609043e78447137a0c6c1238ac3059a09541038bca84ab2f2426e87cf235a53dc368829127ea032412a85b7200d12be0028da70a6627c200fc09d129e146c4fd80050abe14d4223855110d61f3c4349149000a460c37f8241095e007c4de49fb8a6a00144f849f9a8e22f1a4f8cdbf11662f1a4e1c0e512a31be472944fb8cba32a204ec09d0c76270c4a8863b000a27e44f8851b113602744a789fb20de13ea4fdc431000a146c4a78bc1195233fca63824d03d25bb24fcc09d0c76270c4a880050a6a02744a78431178222cc6d444fb8ee22f2c6848cb3062a13ea04ec09d0c76253c4e1800513f22f34a3c8daa93f3226c28d80050a6a154443587cf1401027631d89c3013a26a6002894f179a26a428d8996813b027429a8005129e146c4fc86a313f527e64fc886b0f9e146c500d477137927fe9f28cb093f751dc257cbc9095e2e424fcc5510aa614644fc49f78a5652741ee48e98172152422888e893d321ac3e78463a27227a204ec7750a8a14ac04e944b0c7a118a497c2c7125d27c6164915705e25842341c535065e00420bfc68302fd27b619f922c830b00040c249e9a7ca546c5c449dfa7ca546c5c349d58f9e21acb9e49d19146109a3a9d3e52a362e2a153c1d30ea6275400082a68f2314d47178790939b53dca8d8bf68fab51c418a87d4813b0c7c3ba85450676116c431852b23661e24289863d07a2026c04e95a1272d18ee4a780050c762d9ca3c8c448c77146c31d49bf888e28240d449bda7ca2df200fc105003d157e5428bc11b52157cb9e463b929e18ec002822b046e2f1a31dc005129e562c4de863b002e08ac5e6463bab16253c4de863b000a26fc299822b17962f245e680232a261a0412b8b7c937f00144df463b929e001431d84dd04562f2231dd58b129e26f42a2833b000a26fc06084310afe21a4435886d1146452c3da822b0c75243616681c48c7714cc34b8bc9179a24349008179235a532c3cf86650b1e1b4c37f841d083652bc2e083c70c7526fe1158bc0937b253c115800509de2f024d7d3e517fd26866d489b919fd265e2af8552930b03044d0496181523fb24adc4db1b09255e6f1865d197d100e2018f5c929f10f42a48005089a02e4474c0a91fc9064e0c984be91c751e45b848b9845608dc5f846f786120c345e5450f809226ba03fc44500fd017602e86f687e70fcc28741b98372513a140c311139909ce140827280071df400148b7866e258234ac3330d292066192881882fb00140be48a583a64ec23d5c33f11c51e1e18c87aa8e670c2c4de46f78b9e4c2234ac0f9129d095e31483230d2a0d9c28087870c920dfc41582568023137400846ab865a0cbc626469586460d9c3c4469186424f2c422868b829e0b6a323c233047a2d9a2c8c3230dee1e1a257c4dd0a6a12ba2a1cdc303523722287c50f185a09045b1450f846e08ac5d4444bae1a30ca1fcc23d17b10fce1248233047a2dba155d6c702410a5e0e09347038906160e9818484c727ec34a41d18baa12fa0dcd36925a60aac26241aba892062ead0818b13d100d618e9628805317340144005ab16001401a81b90356074413182958ca6280c48c80af0672074c18e862d018a0c0c4ad924084bb280caaa41d18372562c01a85110356151412e8125063a0ce40c68549089a23a40e8425d8672471445c8e16835706e4ac580350a220ce40e98005063a54240d58919052a112c4f682970b6e15141f683f92d1506aeac5831d006a1444166960503a60ce410781b92a1200142a281ab024a205423e877906060fcc45241ab863a14448e28e17036206ac506951c83731524ac58005006a06e412e82630a1e04942a285110672074c18e885b08a6260ca468ed12495143e09284f70a220ce40e9831d05b2283c13686470cb207e4a6c8509a61a16da131c5110672471470b85dd272659da12ec1b92b1600d428881d3000a0c748c99605052a0b34225831d03a60ce41078545024a16dc12e88a504c6166c45b966688970b3418e81d3052a464c19c91c51c2e27dc2ee81ab04ba27ec0c441b9ab1600d418e8339037206342258a850a92114409281d0831b074cb15818c8897152422883e483731524228958b006a144418e81b90186112ca6781b70ea5112e01a958b0a9211440dc8125150a07421f9c2cd03a60c7436586db09ea1d4c4ea81ab04c6166a0dcc31d2c0a0ce428882cd238a385c2ee81b1035623844fd868b0a8613d4348418d83a6275c28441798cfa15ba01ac1b9011600d2046c18d2812175c35a4035ab160c7419d803503720fcc00686ab024a37fc3298a0306a615144f8844b08b6) (ReplayFast.packedGroup 6 0x1c2408b829f0e9e01d40b581a10bce2434b2044f9a2961f3c9e984f927f6585c16f811f02420394050868f0d463422347c14510ee18ac3688e5318264d5ca968b9089f30c6c6e287ef1a0d0a8e347849d10d61f3c4ff8207054613e2347c49d10d221ac8a487cf229627fc9f28cb51966585c18c8c8d27ca04846598bff0142532c31591a70c9754b44de463d80ee007c6da8d47003e01dc2a4863d1b6241bc0d2463d8a6a1374a4195130a9e3404655886b04a60b0418d93f510c636ca2eec2c50d9d13e69f28cb4842b03ac10a41dd817a19f4a8193a106921ddc36286cb09e20c0c0ee955909f109ce18e965e846b0c841a082c504a65054adc82892b6e56d413983db0469171607c89448a9709246ef45178bf6252224fc24918dd1276298886687c70c941f14463864a094c0ac891280df0d2403743e384a656dc1f1443d864254d21f0c6f31c9d066e342881324ba571203bd58b00ee151c00f819b07c21ffc0aa853109a2145c21e854d10d61f3c1a4883f08c511461208baa87c3562c03b85470ffe01dc2a3819b07c20d2400f849d093e540c90086810cfa4e84228831b013318d404c81dd09f350ec939449f833610f4474449d80ee151c0cd849d07c10066a69868f0bba006224ec78308a3145c268843d0a6227a42a643e1803e1ffc0aa406f80de49ca0cdc19b2b150a7607c8700833701dc377817d09a201dc2a3843d0a920a74a818451033643542888759222d066e18e8077053a184c12585492a06114428b817d09a210f4298854d10da1f2443787c310d620ec3e788690a8e0d2424e81d30ff602a4a76939522724ef471882df093e59e412e819b2dd6045c315908700f6240c1f0449f990e5a3466d449d8a2e05f4268843d0a62153443687c910de1f0c43587cf0a8e0d24351880901524e5489c93bd1c62548457b4497863a056416092fe853b0c7428b817d09a210f4298854d10da1f2443488a300ee151c00f92012cbe4e843328497017e37fc635923b053a233c3ac92e50809125e9d0927301e60abca1d8727022e02d4b27429da7421bfc28b817d09a210f4298854d10de1f0c43587cf10d21fec2a38349015253b49ca91391c620b7c1708957053a1e0c68a43e384a60d0c16183e288e7452c3e787ca82b3053c3bb83212a6a07541a182532b6e056c0ac850b0bf6553c461927287c74fe41b387310306479a1e2c32103a62234b0c438187824ca203bd73900ed0c2617e82f3051508d63f6847282cf0b2c0bd88d3001e4ec432593be80ef562c03b8166835f03e4a904167803e059c05c81af015208d41678fc6846b145c3a987cf10d615fc4138dd2835f02a421e8235035e218c4e64235887a145c3a981af8f9e21ac413874c82cf10f428b817d0a6213442a6886b0f9e0c240b381af113644e411a906f059e2d74379811c846b091c1178c70835f21ac3e7833b003e15241c08721016e06ba0b3c3090a2e05f4268843d0a62153443687c910d61f3c43487fb046a059c1e283e3063a53b416f82e12d1a58a458343e3863a58a45ad43c580f6045c07c82471a5d059e28b84d1087a14c42a6886b0f9e21a43fd816729da4ef416f82e12d1a322211ac2350612145c0be84d1087a14c42a6886b0f9e007c1e289c327290f1628b817d09a210f4298854d10d61f3c18e8549070258143904381a77a091c66c43098a2e05f4268843d0a62153443687c910d61f3c18e801f0a920cec18484b5107e5a1c390807b022e03e49de8c8886134f6c11ac51702fa134421e85310a9a21ac3e788690ff625a411a94ed22720b7c170968d1a6508d60be851709a210f4298854d10d61f3c35181afa27226d2074c713283501de074843d035e01dc05c823485470c7c29a84d10a9e21b43da87052d4e1d2a11ac33b09a2145c29a854f10d245249e980a928ee21ac3e794ed05be4fec18f82352d0e58145cc423581163c2c03d906f159503a621e81af00ee007c28b853509a2153c434914927a621ac3e7846329da4e54339947705be03945cd93fb093a0c2203bc43d035e125c151833b0c7a074c11a853509a2145c2a5886f0f8621ac41d87cf10d2213c8a48549015253b49ca895305be039c07487970f2a19942e291c508a202fc06180c5102a0354315807b00fa01dc084948707c60f8427c83c51206127c84383810c5e20a44bd87a68c7b06bc15184970a6a134428b854b10d245249e9886b0f9e18f4a7682df27f61b8c2fa906f18391b8e8378d2a8c7b06bc15184970a6a134428b854b10d61f3c434914929da4e544a982df01ca4fec4a8863d0bea41bc604463da0de33522cdc11f01ca14b637c8958892f10f40d7853509a2145c2a5886922924f4c15184970c7a14b444d859a8c7b145c3398d2d0bea307a24bc535035e134428b854b10d2228c8a4886b05461a8c29a85170ce6254c66b8497197d0a8e21e93db035e0cec151863c8d9b074c9fd886105be19940a282210c56205231ec53509a2145c2a5886922924f4c296883f0b3719cc4a98c868a5b21a48a493d310d61f3ca76867305be4fec69842a3863a0a8c0e987e90a5a193423e8479030e166a296c1d3063a280c40a82752c490a8e15181ae879707fc0fe82fd03aa05442fd82b8854714d426885170a9621ac4349149096a1f3ca76867305be4fec37141af803e05f405c81af0a5a)))) (q (q (ReplayFast.packedGroup 6 0x4e840ee873c823b08549f240d989da1ef2008c02310c6562c2a4801f034a13440118011016e01dc28d849d10d621b43e787c90f6a057406c81af0c962ccc46782cd023a37120d4c33d107d03662a4801f034a146c24e886b0f9e53dc03b80110046057407c886d0f92134406c415d8a361274435914b0f9e13442988d0928f653dc47694cb10ee2e4405080e50c561b448d39523182608bc57f4023802201dc00f815d0046025a0aec1a9016e151c0ae41a980ee004405b801f0a920694096851b093a21ac3e781a913fe21b43e484d10a6208a463d80f92a4251ec57588cf137906a628d849d10da1f2443587cf09a214c4a898c7b196603e4a7b80d9819e045a011c4d10a6208a463d8c8d0a360c2c42f4011816e01dc00f80d9035208b43bb83232a6a094ca9c83430a36088c298882710d61f3c011830b0aaa03941188011065a08d4122823f08c62b0c16181f0846b0c8ca9a8253189658640f8835f05862cba118c2930a5a36fc16182451661008e43587cf0a3608b40118777064654d4129823117420c5408f80e527de1be431195e10cc108c6011822d1a92094c1a187772c320f8c6128231161508b631480bd27421a04395850b06fe1642111c09700471ddc191953500460b049d086270e62142c1b385910b6256420d4c0d9016e151c03b801f02ba06a2103c629017a4e8428586810c92129a0d4d5390a3606a4298849d10d61f3c10389ff27ca0c2c008832d17fe540c1248cae835332ac6d895130a66368a0aec7ff016d001e1bd837d000d0366ac5851b016e01dc00f8155093a21ac06c82530582146c18d87cf27ea09cc32540d9816e146c00f807702aa1274435914b0f9e0d0c9f28cb329ee532c050862b02ba32bc06c831d234e26bc1188aeb058e0f2c0ff93cb0e561cc44c6415d8f9e0574a968b7c82bb4e842a392010cfa142ca8187cf29ee028413993cb058e0abc96989f302ba2bac93995b32b8102de0d48077016e353c11c82491b8502de116801f00ee06a46da82231a1603e426885310a36209c435886d06761f3c3e487b527ca32d4a90947b166a2f3416680b71b8e047631d811c845b007c03b81a91b6a088c68582391b92146424e886b2296150c5e6886d0f921f3c07c84d110ee23b4a7b94cb045a1b4407280a10c5632d4a9181af1669088e0d48077003e08e4111831f0eea0cdc6da851b104e21ac3e793e5051232d2111c01f00ee06a46da8dc90a32127443587cf229621dc47693e50da203947298cb4835308e411181a900ee007c04b80e91a0a092467140e989a214d4199871301d213b4a7f41a9846a099411181a90eea08e41a082a30646094ca9a82c503e10a8e03b851b093a21a4435887522921f3c3dd82072cda0cbc65793fd1951099611181a900ee007c431851b093a09948d78206846b088c11c8077003e36bc6a3851b06ae368a111c1a920de007c03b8239035208d415182230a3601dc24e886922924f4c683870523062682111cd05044636fa151cd010a3626e41514235846a06a411c906f0a3601dc1f0833b063e1dd423982898582094ca9a81f1a7de1be4311828903e2453a239c49d10d2452443587cf13fe1c14223918309f50f8628d882710d61f3c9f286a3195d08d600f8077035208d4151d06f1b6108d629a95130d4632aa0d4c51b003e01dc11c8155093a21a48a493d310d6452c3e784d10c7a08d40d48ce30546341211acdc11a9a4f942aa8847047e091465980e51b8a2f2c1f08b328353452c3e7823511ae06a41518207184a2e8412992930642000423942359a920c2c423874909f227046df8caf178e1b4411a463d803e01dc11c8155093a21a48a493d310d6452c3e7863d1a123414a7b885d2996235c0508b910c56469c609463d80ee08e400f8155093a21ac3e7863d27ca1a8c659463d867601dc24e886b229621a48a4863d11ae06a4320868306361772341d14b00ee18f40d487cf137a0c748c489ae8c831274435887d093a21ac3e788692292134429a89ff137a544c3668bfe8c7b1f3c4fc93e5063a1fbc65742a3865e3cbc34e940281d34f4c07c80e884cb0994268849d12ea21d438287bb2cda32c2132ccab1b620c1c34142398a36007c03b82a30c7a0c2c32084d1093a21ac43a87cf0f7615549f295fb01ca099465a8d0b2d961be45e68959058608e459a452d8a5a341a320cdb5065e242c4318caa8c7b0c2c31e8531093a21ac43a87cf22961eecb5693e52bf61a3c6e48cb51a163cbc3558dc70c8207ac5e646ababf6342c12980a100221aac0f583c517991a3e26882648c831bcc11a463d944a36d46d98535065e211c3a4863d1a0239444e796b3061e20342cc861b22925c2c38687110c8118f64238db10e9232ac3798235178613e426d8d7089f354340a2886b0f9e22ea151c51b054618f403b849d10d61f3c27c886320de081a27cc63d093a21ac8a587cf10d24524151807709f221246a78d4d27a621dc67186d1046a1a3a365c0a71721192ea388bca89f318f424e886b0f9e21a48a482a300ee081c9f28cb519664f4c63d84b50c950a8e03b863d0546218c151849d10d221ac8a487cf229613e46a78d4b1a9a585ca7b94cb184a028431593570d1f54b45d044f9893a21b43da87c910d6452c3e788690ff6452426884f91b8e3724476887701ca1b447298d0b01f2) (q (ReplayFast.packedGroup 6 0x2140c5413182c256cc098416185a608bc347401d8066020cb9c862702c218340c5935d038200743c98168831718342c281c524a646f40b1c5eb013d0586045803302631a3c4e9809f993a13bc6534083ae7200cc313833b0a8a003404f84cb0106002c6ff822302525684169835103161a3c00e86c704be0584045813082c300049c481628107027c26597390066189c041812508aa0b4c0dc95b302c21a3cb0087570c020e3426240838a8a5ce40198627067604a404182d3057a062c0b0868f003a04c6b0093770d5e2084098409fae7200cc313833b013e37fc11182d303161a3c04584e30339088e6ff95a100125ce401986270b0e1834355803d052e59d427182228d571614021882e8b0f5ce401986270676062c34781ab8116161c9d78a88813f5ce401986270356049422a82c905a65124ad9809e88ab1514b9c80330c4e0cec22a96870c1a01ac1789611010a1aaa22ad5b302c21a3c22a858683571514b9c80330c4e0cec09495a101060b4c15e81ab013f0584347875520e9020e00f97390066189c19d896b079e151409481032b42020cb4382f3013e4ac4355c60d0b0a0714a3296512395020e2a281290206568401981ab02c2020c2c3868f95da13bc57c4627991e13bc64c426f81f21c2425040998a5213a41ab403380664e84ac58099000a02f42ec81a9063609cc160873d0d9258a433285470eee00440be85290a260f0413746258c4a21044ce426f8a6208bc28d849d10d221b445187c904de189621880c1083509be5808b3b01f2557458e409981320042071d3a1017a19f4415831b0a8e0d243bb826e81334e842a381a90eee02f404c862729a6189445080e281334e8405e854703520c6c1a487770cfa1a8c04c882b04df589429488a108b61bec1b7957d04de122204cc5d906920262313c0190c4e22da33ad47b11b119be21884cf818259c222cc55f0e810e061158bf4859f133c3554135866a146ca7f94030e161c3c3378134815b1c2468b4033ae7200cc43180b70a3608ac277857f10d61f3c8a58675015a0b3c329884912ce579c58c42cf8a362fdc5d7831929ee23b43c0877f06760c6c16780a101ca18ac36896870dc102b628d857f10d61f3c277822b015a1524096817d000a00d41bc822f16b90de6268854929ee0284274808b080902b628d857f10de20cc435914b0f9e14cc2a48bf712662fd43b7831929ee23b43c0877f09ba028405280a301ca039c31586d10da62a040178bbf06ca52641bb8379034a02b42a288a108b20e0233ac51b0afe21b43e4886b22961f3c277822b117205f426882370e4100ce01980b6826b14d428d854f10d61f3ca3d9139026900ceb9c80330dae1cfc1e9867509a205f411584db176519d619a86970a36500cb98866f0cea1d340be85350a36153c435914b0f9e51ec34783190efe1b0409a474d8a360cd4a0186750cde5cc4382870b0a6a1a5ca3d81351aae21246f141358a6a146c2a7886b2296500c3b88319028a1dfc09a84bc8e7f3564b9d8de70e9a134439f474d82fa2f64a3e87cf10d6192c6c2473f863614c4413947b10d621b45ec87c9108a0b041668d17035e2cfa019c8630e7e00cc3a684db0a361fc46bf474d8a6a51ea019c73f0066134426d817d176500ce19a85350a36500c2a7866910d2354c6ef8bd322920c6c002817d2c2e00ca39fc2371bc11c866b58bf11c1a0c64a7b88ed0efe1e0405080e50da218ac72995231a5e06bc5ab471b86e20dbc44e470d80ee32ca381c377220d03b663893d31835038698680ed01c247da142c74310161c245ce415d850a0572380c0fb261919ae3358de48bbb075483f40338a3619e40198ddd093a03a443585dd1a211bbea3c8c008dc7111c2188c528daf193c9f746cf96e651e462b43e785fa0c849fa83e7029e2b8a366c43119751ace65e88f719b51aae38294fe8d1f51f45eb46838e365bf2330ccdf09de32fa325c4db10e51906398872b06d61902324c24d06621efa320c40923d20dbc42b45c38c52170a31ec2f1260918a631489cb047d18a61d383b3076a3d92311cf752bea0e847b445c3a1563dca2d8c04906e513c62788d871bd5164617c81d7027916362ec8188884f002407842a38922126c08a4257860e0a8c1a642458a3e4f943e688a309ae14dc08e9695084d08b6295824482bb08b419180bd04ae1a040ae45558c9e18a4aec84a705de1a043ce85d30d65150e29587850d721bd436b4215842a476227dc0f909f5036607580d9022914b6454874e8a1714ec4e84505adca1e5227dc0eb09ae5654384853701b3047406c87c489f30df40c444f189aa135c6c8442b88562202269c4d30b191266204840b06e211ce1e7802488c7190c32a850a84af1d6c12b441f88b627da1f1c499083d0f8627093f686ff0d7c0aa437d867e05ec16583db2db50deea1395c886cf181c32686bc86bf14dc444435786321c0a1a1c3432a221e84282872b0e6219f41c286bc869f053c8b689e30b860f9a196c50b2a2108d611a8388855f074c19c831d0eea194440c84f12c72205450784f52cfa09d41a742a3a2ce09aa144c253051d0996ab982d6848b0c943c693ef2cf908fe8729115075e3dd211cc2dd13da0b6a11ac65f042908c6b508a071161088e30281b10e7d08562ed91cf043d07c636c873283bb482c29b815482bb) (ReplayFast.packedGroup 6 0x2fc4a3c8de080ef00640aa40358c1a1db200ed1bb03250066b9d8010800f007400c800700ee2ffa003c01d0032001c60384472b160cec01a8c0d0a6a026404f8c0b0a3248bc2a88b5f10d621bc18e817d0f9e20cc26880e9127e46b447694f717f218ac36880e501420b245408bfd06ca01f403f83bf15a21a643c886ff0795027e003801d0032301c01a8c0d0a6a111c27b947716bd026600e80191812007400c8007180e111cb9e88692292137401a8c0d0a6a51ec5af817d10c2199c6004035803a00640038c072b16151c09c8c0b006a027ca938b5e806b007400c8007180e1524ac585470272302c28c844718121374b9e89bf10d62d7c3e7914b000a532c43b8319057a047a00cd58b000e00744248019016e006404c80e701c6039c051886d0f9221a48a4886b02fa0c6c1b1803501da094c16093f518de091c57140ed81da0574074824715a5057661081af15c9039e26e84d118bd038e04c831b014621a443591490f9e038c28d947d16ea063c5b5825305824fec9fa82df0b362dca071d47d16e1028e2a98447104e317204cc8630145006600885470a9204e405181a50132038c26885310a8e04e43bb831b06761524639882710d221b442787c90f6a039c60f8253092e56dc37d801908f5039e294826f2b2a26cc22b80e50da2222c28940998a92069404c80e38a321274494886a8147001405180990dc6038a051c00509ba028a071c55310d621bc3e7914b106651f4a7b88ed299621dc5b88b6f0142039431586d1150219c45b2409998de31cc0dc8b72800f001c00e85492b164e8404c8c010862038c60484dd036e300c1718bfd09d21c0a071c01d0a8e146c600853327421bfca1c88df17f2300c07c84d10a9a21a442784a506ee2ff204cc549002206a418d815d0a8e480434093a10692038c0d2863509a22164139803505821cf4364809915c6307c0d791f3104d026600885490a32127404c886a81c7001407140a391c63152003c01d2b16067449d8c0d016e14d4b9d8c0b0a320c640db8c0309a203a424e947b028a2fe4434886b10de2d7c31591490f9e452c41984b529ee23b443b8c09014200b405180e501ce1b442cc86d310c22a0430d8c0117fa0d940039498836f007400286ef16bd067605b85492e7621240ce81a50a6206dc63b8c7309a203a460f82c10a36209ca3d82cf10d621b45b982df0f9e1f243298121023e280c05080e5116e57b41f384e9011618e4a9041b78a321524b9d819d034a212424e886b0f9e06dc3299723059a0de20dbc519093a21ac8a587cf09a214c4476887701ca1b44729947b031d0676b9d88490a8a00140ce8c7718e619dc5b9419d8a32001436e802f114255f445b818f28f227ba0c7cb7516e226e45b0418b8afa5b7a09ac3c1014b1514450408389ba2e1a019c7050e263212011c53119aa0d745c2401d804600cc00e958b0106027c0be801109ee209c435914b0f9e029411b8cd6814b004400285491241027e18e85472872482486a854706921ddcaab81d71061020e019801d004605f4008958b09ee209c18e84d10a6200142a387770c7e4804b2f86650d024e8437f82e30106027c268854910d221ac43687b50e9e1d2c2c984e9220e029465f837719490296268822f0a62146436981350c4a19bc1bb83c7079203dc43f896f014a001a09acaed193a4f2c0db974c813f336c65e86b30a3618944358529045e0f049e5890902a62bd2041c31d2cbe480446794390eb21d5c0459409031e570403e8ae88047007400885470066008cac581390a92480433293a10dfe027c0d2853109a2058c04185190afe10c443484cf01e649cc6ff89db09d24944202409fa40219943bb851b013e2e1c5bf84dd0a6618941e088a0813f51e4a3e87cf10d6192c64e402380665ce400e81350a8e1524011818b091a14c4268819d2872435405e86ff0cca027a0ced47b16f1062e0c5879911be32420c5c1a5002e2de46499527192d04d6019801d0a8e0d243bb854911be15b405e95390ae215cc3329267025a1bfc04fc549004604e40d2853109a2058c28c849d10d251ec5bf8b7701f219ba00ec0332e7200740ce817d013e04d40c542bd91e253da09ac335026a088e28d87f0826b088c66a409f82fa02dc329813519325cec28d882719be21ac43783190f9e452c4198121023e21dc05080e50da22a04660809f06ca097e1bb9498826b0cd412f83350d2e02dc268973b044604d466d425f992a088e28d82ce8373111c4ea947c833b0074019819d03572e2ca3c8cc0833b14d4277808282c751ec5c4408396fe22cc65e401d80660074041816309ee02da0c7c01b0881058e3308519011a058c277818b846e33620b1ccc10bea32ea046c4470d99020e01997390c4e02341698082811b00742a489831695020e1178082803b5ce40198627003a12d419d894b016e194c046817d063a0d4c045868f013e1344040819d0ec256f200ed7390066189c00e973b016d05860e088ab248504c622184311939020e1158abc803b5ce401986270676152404181a50a62134400e86610a32153c435914b02c2198428c8009016e04c4b43860d060a22ac8de8163007600e401f877f0ace1e020b1c60d0b0a494c0b141318d1e06ac8de94a3031e4c9cb28876b08ea022c0b1401d810600ccb9c862702c20074098860d00d6))) (q (ReplayFast.packedGroup 6 0x103c23c801783a60cfc2079197030e061423e81fa800f001c00b801d0452524c0be87cf0d9e21ac32588f7186d007600e906f003a00640c68535002e001c0f7844102fa238c003801d0032384c0c641efaa2631520c6c017000e001462c8c710a361b9200ec00703de09e400b8007184e146ca4987cf10d615fa00bc00704c200140c68535066a02dc277833d042e006400b84cb09a2136c0be81550a52116c4e488c50f2a1bfc914875f0da2360cb308bb2802f0cf410b8019067606342778005016e001c111822902aa151422d84e31dba526c450801d079a42b439185ff024a005c80f82112255088e29a82292a2651ec0be8bd4842f0cf40c68535000e23bca8284dd044641bc10b85190703260c2a8422389de088c6ee433d831a13bc00388ef0c9634dc13cc2792cd90a163f186b6842f13bc1118dde831b001c002818d29261f3c435864b11ee36120c6c005016e001c0f7818d2e7608a40be8216831b07bc0028007050a383428d9493088e1f3c32e886b03190a160f78007000a41bc142822902fa23bc2a984dd07010a160028936842f2fdca3c8de683df1104002817d0509076e2188de6831b00140c6906f1bce44f4706418d800a379489e8e0a827333a4aea8d04811b57546594089847a2e1200bc8a109c60f3495b85db24cd0016ac583c7002e00140468089113604e2046c6e9027102262178089002e0f1c046854703a6001418e833d0eee055429881db119e435405e85110a3648743ab8217031a1544ae0886b23122bda0edc3c70112005c00281550a6210bc046831d0a361544435886f10da20cc3e487b509a2462466b8cdb077a329209cc31d0c26074caed87772742212c288401788b2151c0268089078e10bc2a481db002e482405e81550a3602342e385310aa204e44358011127e1f3c315846883b7013404483c7085e1524008808d0a3604e42389527170e2dfcb9e831909ba14cc43591bf235a1f3c31586d129ee047c0ed80a101ca2a040f7837106de0f3c44e888a88e3013465d9479170904e60268b8928f232fa044c547011204e400840898112005c11481548113022422ac22902f902262178455011207660ec8bf2811313744d38447011111a61b794f7014251ba0c8c43103210f1e1e384598f320042044ce090112377a1e3c42f000e0f1c220817d02aa005c22ad49325a21f3c3eb886b117e192c6cb885d17750f1e003842f088205f40aa80170a36524c3e7886b0afe0f1c223973d1bc5112e26e8cd4877b01f4aae85ef077a134a217c019085e540c00b8155088308a4003442f8032540c00393a10dfe146c114817d29261f3c435842f0c9615fc6c0442f800e1afca89853317ae08ac62b442b81522e82202c44d0a850f9e7b481e903ce3dbc1fd8f008797348c90e43c98fa21f24b4043c797de08ac637437d8d0e16ec263876686f307ec0fe85b903aa01141fb80b486d3540ca9c88950ada181c16981c511565a42157c2af1ada1c24676435d81f20472171c2e327410d56649812319050d4629584850a1e120218dc65104590b7e3c78458859f14a424c42c1867e516215ec53708550abe246855e850b5c242254231ae7e08c213ec4cb0c5109c62ba837c84df0c7cb1c426dae760aba12ec0071809082e05785dc82bb0574105423189ce26520ecd4791bc506e665088f5194906de0db81eb0ab906de5479088835f51f45bd41a986de171a0d2c42f0cce1e420cecd3d1a6e5b446704191888e37720b2c71502ca06420c9c0a90d95063e0c382be82cb1784262415d8b1629d208ac3fd0d7903beb508231140e18443b4404d8a9204b402682611136001a076c3232819038e88b906709264402051c39f220501be7c28f3509363daa028c23d15910136026848d04c2001c02895030a9204b4351873b0146038c092806e81c712342a484d109d2022c4ec406f846a01ba028c261000e0144051958a80df12342a4847109d241a4883849b225d0146ac5831b04c2001c1a28051024a0d4c03781d304ba09b40fc8261000e0044058850880ef1c14142406f809a14c42688675009a1344246854909d201ba028c31b04c2001c1a283530d46013424680770eee151c90093a124e6014434486ff2ada03cc393961924c6059414780e509a2045429887c50f92213c43684a109da153a03bc01104c2001c1a2831b06a601dc0e9825d0cb255bc254407790c61a8c026853109a219d404584d10aa620bc050886b0f9e21a48a4851b28e253dc5cd93d317ed01be229911680a30bf4129806e809b562c02880772b160984003805106360d142a2801f0a5258e405186a301c60314092930d011616dc077809906e246dc37d86e704e209f423c928f009a062407686bb0fc64be4a4640ed868a0fb41fd84690d6a0c04b1b40e38a5215141a296770206022cb4f830103b222844b580ef06e246dc37d86e704fa11e4026821f07da47c435d405180a2007c071405180a2038e431815480a3562c130800701c601444c180a3011609840038f7d024a4c3483385b701de223a073c45b0a52271c1e6871a80a3038c2a283d32b16098400383450a9259dc051802f0116185c4c188a11efa446c80c83cf00a225ac013809906e2262c25985eb21d6448c880859506d2172c2fe40e38a92114a051c31b06a9027e0ec907e8133116c8f1407f888e) (q (ReplayFast.packedGroup 6 0x375a0e6c0051b2506e60028dbc835f001470341ab800a38120d2c00517d506060028d9482e700146b94151800a364207fc005193d03d60028c3a81bb00145db40b580aa0fa4236408d862a26c202ec69b0c42187202bc0a91a99009e02096d500ae2294013805d0ba227cc007860e80bb010402b96d5034a009c452817b00ba07d40c0894680bb01040fe91df02a6015cb6a81a5004e0c740e9916d114a0cfc02e962b0109017617a80f502f60714165812d024e030c2db85fb0c7a493c04680dd08d65d3a013c0b5114a5b54020805703be05440fe817b23ca16940e1803b0b5e163c2d6861f13ca009c9ce8195040a0a4c092805d01fe06ac84092150fb21a4c84f81732752016c82d41aba68a4b6440d8693035648d483b41ab835641cc932904c835740fc88494df210503fe1c392150fb21f8434991dd01fe0e4c1d4836d07ae3f5a07fc0ff21be416c932909881ff0e74944909c80bb421c90a87d90d2601740d5928901fe426a0d5d06121f6499485040ffa5120e5c852405da68a417484d805d21b502d602b844e811b176423280ff0b8e1cda02bc04103a65b54452817b067e542433f804508f2103c18e80f50322049409681270c7a148c48440458c9a084a020c8a52daa02d418e832103e605ec7fb81c3037e53140d5804105960c14050804500ae09240468caf25a236fa046d6d50cca229405f808d1c1637740ee8888811b5b5433288a5017e4b4466c920b06fe32ea022c19503be02343e987d10f9e20f43e4880f069a0b941248dc11c12335c28f80eb2dda152c3b983c308524d141ef40418596183c91d8041008a0b2c7fb80a10cca02fc9ce918f089e06e4905815529ee1f3445181af124e03ac64782bd192506be69e8c8b1a7e34dc1228d34835702d40f9817b114a3fdc0e186092daa19fc19f9509083202d40f98321063a0c1445280950142199405f817b09f248eca6780450082070c357939d035606e40e681af03b24b4464541d9924e239c0758c8f084632320e6cc990776350a0dccc97077635020d7cd4b0bf235520d5c1ab037203ac0d7918b023506e66538cb50872239a0d7c0eb124e367c8ba8da08357015c04687cf12b90236b78808c80af0cbc02b40b5914a02540e981ab003a07ec02180b4803b193400e41abadaa22940bd81d3012a226427a923b299e10dc0a891e50b4a070a0d2c1d3039a45fa09fc479027e08820c8c7790ef606220c2c0a701522b0a0b1c16302fb0d1c9cf4163906a515a0afc2ef267d05163298c6482630014b42407980f211446b340e9800a560205bc5c304fa02dc11f83ab21d902de1db96e0812300146154083800a057a03fc9b7019a034c7884079849208f45f6404dac8e1dfa019c0050121008e0029566803f00146ed4019800a01e2008d5ef114e22a48a487f5285e1e52002c04d0009001e0e98321078a18bc0fc4005803e00cc29a8005026251da002c0112b160d2c03f8003006614d400280b70632146c011801f000e14a45bd84db0c96110c0a2886b235a18ac3e787870da2047ca7b8b8701ca02844dc8a8100322dda03fc0330a6a004400280b70632146c011801f09a2209ca3d814510d621bc31587cf229620cc5bf811f29ee21dc07280a10da22a041b2825f16f500661b881852b41004601985350046562c008801f0032058c26d8ca48067008c00f80050355008eac580230066007cac58011000e09b40be870d01d2194c0578c868067562c008800704da007c002802319bd004600f80110efa00cc29a807f01062e1413d81b8810701fc01980110ce614d428c801f088e549c2a8893f16fa21ac437862b0f9e452c41988ed29ee21dc07280a10da22a041b281af09b601f435283be80ff0044011958a8067562c008801f000a3364a938b8b004705f426882788023007c003851b2b16064429a801119ae24445c4817d09a203a46438cbf034a1bfc12396f915ed00460c885352b16007c83780110046020c488844a80470644ac5906f0022008c29a851b003e001ca3d854f00fe2e145c38869137245245bb8247020a07ba011c5350a36007c2468023122240745c38705034a2dfa008d58b063e41bc0c885350a36007c003817d0022085c32d84d1006645fc2a794ff014223320c8d58b0a36007c003800519b2337c0c8844720de02dc2a9899719ba21b45c587b5042e088c6444191800a136c653407fa8f62e0200fc01f032201fc0ec801103b6146c29a84cb000e13440aa8211292603ac3e787d72b5621ac45f86d10aa2532c210862b0a52116c3af86b90cfe1c8a108c51b29261f3c435838083b7146c26d94930f9e21ac2bf8d8283b3007c00284d102fa5c6ca3c895a80ff064400f84cb0a3601fc29a801109ba13440be81550a52116c0ec835710d6154447b84431b010646ac5906f2b16007c00c851b00fe14d4a4984dd0f9e21ac0c8855080ff0014b8b401f842201fc002851b03b609641148155003e116c271852906ae21ac4aa855284f3001c0be831d0dda541a12cc005134e4b442218d9e83b700140ed89a6815f280c057407f80fe084629a821080ff0014ac58455134e006403f4223800a02dc0be863b22ed085e3ba865b015f0cfc0e9831d234e0c0c05880af04b216dc4fa80248423146c477854e83df2ddc4978abc831b09245ab418581fe16da00ec1d3067e) (ReplayFast.packedGroup 6 0xbb600c8033070e093418880eb035e1374199831508ca0cfc17687b902364e5405080a708aa246419e433f803200cc0e48213067e029c202831d06790cfe0e48387062203ac08d84970fa6050441e833f03c20cf219fc31d06aa07ec22a862b1c010c560d7833309ba093418880eb00320c5419e831d067e0724202811b092e1f340a088a306aa11541528212880b0cf405080a903fe11c422a433f8622093426e81af06660c5419e82ed0c921ee40a0811b272a0284af28454862b029c0e5965a8327218c0c94281a34a0a020c9c01927b60064b9d83150882110c1bf8193277a147c3e9883d042250ac115862b080a111a18ac0192e760c541e382e5277a02a428f87d30fa220f43fb82810da25d1c315942b06090c5600c8315067d0d4e11d827a867f5cec1e2951b0fa620f428f973b078a029c0ed942b045618ac202825c862b0c54053965485e30cfc16384c505e20d4a262c125058e491a1efc3c308520f7a051c4c5098e028c2698f6a80ef01dc40541a3a3ae47620cbc1a3032e23fa278c049133110ae053842a80931364024914c89df510c6a04287859a0a1a276c4ed1a7d0ab60e181c7055a53c21c2c603070913b6a298d4289c742d485d83991ea90ac6270857705624fda174c07d1ea63d5c1ca8f508303060406e833305d11206115848085d3200418e82e889bb1dc43b781ae89b741ac7c481092091134e263839d1efd131e26280a307660e6c7b640a3876e0ed405144c58c4657d41dc83a321f50a261908288892b0a3c12982da883f125485f40ed81da257c2c0859e87bb08a4122823f0a421eca1a7c76707aa1db20eecc550cce31d2076c95f01da0eac1c98f6c81db3d941cf90de80bb01046a4812b03b901060ee804101da370402e8dbf06131394392405d81da37040ee804100ba370c19780bb101a4524184941d09d6242c3d9896d03410c260ee86ff0e0e23540828d0480bb03b46e0804103ba149c270845b07ba107c02e89c681db01040ee82a9101e02ec7288dc324163412020c3091b7e36bc0768dc3065e13146e087490342090c11e8b2f178e0b441198d65069e312c462804127a63412262c3091b7e07748ac81a1087e21545e340ed861236fc6d781dd0d1a4e8468286ff065603e429180ed03422514290823d1b82024c5e340ed861236fc0ee868d1a0a36bc0768dc1098a13546ba44c5847a2f1c6d780f9061236fc379889701ca393c1218b2e861336bc3f58dc30692135c3a1834b017a4e842ec86ff09a6131c0d088631b82225ca1e823d01ca1b445e384c5064218d4ace868b0611134e3f58dc3274202f42ec81dd06921ddc07c8d0509a60c5c6e092d10342094c40f44d3847a2f1a0ebc53f05f2074c0eb897d273d134638284cf865e5732263c0d909d60472262c77702b2567421e44bd8de64532259c0e5112d128661e82331a790b7e9b9927300e30e4403892ef2a9d0b162fd87fd00490abe16f82af1ac10af66ac93fb1aa10a46382871e813f2f7425084b3057a12f45d484c50d1a2fc429c824315920b141299413057a45645f784bd17521a345f886f30e020a44012809f283a1bfc3d583f2813f12f45d4830d118a1f3ca7694f7178e02841f9800f013d131615e84bd175206843468bf10e9203ac5f7940d05e2090c56482cb28262ee426a807d206621e47ab44bd82560af2259c2bd096604ac5d444b3972e2f745dc80f909aa5bac3e488110245128627382bc879303ac1e488ec893b138437e449984fa050c1dd4403824a100a24bc0eb2d9a587a242d2d100660972240c22f04bd0fc60ec82eb03dd0ef625a812c86ab0c74aeb41a9871246f446e418f867e1cd40c741a1877a0d54044c1a119ae06a465784f7011106a61de81a119ae02a428f842519b20d241c5808883430ef40958c9307e2320c19581a1112632ba0d0c1a10466301a0d0c3bd07e2320c290832b0342139c2918481198a39441879729101a203c31580a122920d5c9e9845d2b9633640d480bc87e306841de868d19b20fc41de812b0fca324a1f8c1a1077a1a3466c812b19260cbc11e8481198a14e44c4941d0f2e1c3c385830f0e66224c30d84bc83430ef40d083558256324a0d0c3190902331466a84d70696121464182d706aa0cac07c870910220fc447c87c902d6179c08b80750342071457944858a42120466284d70fd633649d086ff2e821b4439580bd047a2e143be82330486301c57985c7004e19640a9836f0b724f2c2f3852c89030ef40958c930552203c05d835524163362002c00509e111ee002891488f30014ab14471800a46d2234c00516d911960028c6888b300147014455800a36ea228c0051b49112e0028db8888f001460c4443800a3202220c0051a0510de0028cf488630014692442f800a349a211c0051a5110660028bda881f00146e543d7800a34ea1e3c00517050f160028cac877f001466143bd800a33321ddc005199d0e1e0028cd087030014669437f800a2e5219ec00517d10c160028bd085cb00145e242bd800a2f9213ec00517cd09ee0028af084f3001456e425f800a2b1a12cc005160909160028b10847f00145a74229800a2d42111c005165908860028b20842f00145a64213800a3762108c0051a1d07e60028b3883eb001462441f3800a31420f7c00518cd07760028db683b7001465c41d9800a))))) (q (q (q (ReplayFast.packedGroup 6 0x544290831901120134b0b81f1184659849688199173d060606e808907ae132c27384e102a250fc69c417381120374a79965c81ff022406e850f07ad037609580dc81eb02a470040dd8066006407f80eb02e61dbca7592d10bca1f343e881510c561fdc06e80f503e20b2407f80eb03be40d40f588ad1f8d03d600c80ff02e61dbca7587cd25a2054407585e50c561f443fb80dd062207a4b0f40dd8622037425a831d03e20934b0f8141030207ec0cd81c91bfa03d20b9c0ff01d61a5c0e68193063e5cecb0281730442022c054807b1e163cc427a956883334a4c64540898492022209dc579012d02ee27089ea8113069c0448233188202ecb108307011230f44f584cb0a420bb40a8834b27421bfc0cc8bfd047a2d9432996130a4202240f695ed22a604ea0d3c08906961284b108307034e02ee239834303e2127411980890176310c1038c3c893b57543eb88bf05da05440448233188208f48ba824316ca2ff40f68ad688e702241198c34868708cc1958089112630d2176d62109ce0c1c2398089069615b417684d10de10bb618383430696022446f8097017a1994185849d193a2ff41768c9a893b0c1cb1093a10dfe0d2c46f809701121a348a981f10e861714290823309a511ce044847286870c1c044834308e708cc61e43438d865882183c089017608cc62142e18a7e0d0a044c23d0111027629f877709c2228407e8103013211ca044d621040a0b84017830713c2127404482490a59022618381f1093a58841a2838b13c209246cc809d01111276b108345071627841248d990e8e4b4419581510d1a07c2183c0bb060e09246cd4307817658842a093ed1b420c1c3168ca701be4b440a84307817635ecaea87cf101e090c0918b29004e07c2170d62101762efc4f0917c817702ec170823d17650b86183851b017645a417043078dfe0c1c05d823d120e2ecc29d823316ca0bdc3a481f116f61eac1218ac0860f146c05d823d177902ee28d80bb060e32941248d990466090c6208b27068a073a05dc0bb101e58841a5849d03e220348a493d3099d127627c849d005e0d2c949961289f31274183824315d1127624e83072c4207b429881510c1a14cc27c8c9a8a67194c411453181760cbcb10834b101a203c8a493fb099f0aa404b449d860e09240448243164607b616181ec860f1d241979735101a146c1248d992c421504183834b121625044c8851509d6127405084cf0892194c06f86ff25d6264c0a8837b012e0e0c46a452d977202249498c3c8a370cbc28d852d098e02ec212880d0be21272296d62104920cbc9f6804191260102295d29303e1146e27b9621069645f4118844902a215e43f58096867f1504450845b09c223541e791c3061f0dc41c142f7865e0c343a3830f0e660bdc267833f2d6505462968d3f0a6214b469f85330a6a14b469f851b02a24fb46ce852d1a7e14ac6cf862d0e92328a29ac52b1b3e14b469f8d7709f208cc61f8243047a0d1459281cf177514ce11e8bba8a570544985852b0a6309246cb452d82560542295c151261605444f0851b846630fa28cc02f252513e618594ed0f9e203c1978243049208f4119851f024607c448580ff01122ff45748b7b27da009a24ec17322920d2c27585211af214646bd84f9283a35dc37f87050e0e025c24e81f08a3314846bc851510c6326c04984c71281143ea08823109f214265cf8501848234f227cd411046245f2269cc41187e08c425044d185a2584a238c50127bd08c63be869708e2064c09584d30efa1a5c238819327da456429384d105aa1834375891b262a1e2492b83090462139c43293b708ba117c33684f9090e4e8c078803b038513e6929898089bb3ea47d683b11df5134e269877d0d2e11c40c986eb09ce501c358876c89a71df434b84710462064a238c47120de04b2268c77d0d2e13440c9918d02591346549852709ce4c62263c0a7294d12beba39315025911c627384ae886f0c841a480bd274217640eb863486f714e426841f183e23384095843683e310dc0f8915308e2278426341f189a633ec186837b19f20d2c1a6880f0f9e14840f8823d0e665ca4187811f18f22e3c36880a10c560394a918afd01160b6caff437b89a633ec26e84c719de10dc1bd878f061a278460880bd27421994bad82ed19e113762698cfb06f6131c361843686f710dc1248cf706f6035c677437b99fa33c429d824919ee11c418694ed00421f34315824322920dec57e44d3886e04ac6708437047a2e3c9f684c7849233da262c6a9226111ee9eb837288e30cac1978cfc882b15044964405a18242e41c990ca827f0d140bf813e87e30fc4019840508850fc6096840500660e0401983f103260c64217854508b6076c9ec88c50f9e452ca76952d29ee532c1e283c7014218ac29491a7140611ec2898415090910be0198333077e4fec07c88c70f92557423d4405a5a2064c1f8c69700310f2e18f9468867f1b0430d87110f490c56036930e85db14dc42642e18a76133a074c44b07e206aa041c0e90105084e05480a705c9064e0c9812c83971c4c48e82e1099d064e00c8193085e0cec019838705da1ddca8185472742084c23283150392072c19e831d07960c0a18ac42f08ca0cc4060824d062203acb878141062a046c3e987c30ff2073218ac0a10152029c22a95e50679) (q (ReplayFast.packedGroup 6 0x4aca81819301db0fc41dd807d2ded028e01984490af1016622480a3013a0164255811481c3038416d82d9025600ca070c3452cee5aa40e982f301c21124b1c808281cf15dc543804881c3022c03f40dd8a760bda040c0810021036605180108177008ca45409b8a26026c094409d81da004204cc0ef0021024e25284f3094502260a1823e806314a429083190f9e452c1ab8121299614341ac401181ba022405d8d3d00623504a938b9f09de34d404c80dd011200c46a083190a42047c07283d70a4a024c69c80111a8614fc3bb84e108b6120c073820b0136228204cc0dd011200446a180931a7200c46a083d70a7e1ddc3eb88bf11be05448ba887719161b4427088a101320274070894c8177022406e80111a86024c69c83d701b202ec69a40d981ba02240498d390022350c1a483d70a7e1e8433e813d1a6e278461180c10f3e1ca4a31920b0062350418c94ed015210a411587d3173e1f0cb09889501aa078c1c2807504c9024e04980dd011200c46a083190022350c1eb94ed0f9a1f5c45188bf12ca34f44f08d37017a308c29b89848127022406e8d35091a00c46a080111a860f5c049815101b203cc07c81f124e64b4464580ff1a7a09040b140ff81ba02240088d43006235041eb89e108924e8407f80bd13b619045cf893902b207b40cb8b0881b3022406e8d350126054424680311a8200446a183d701b234f496895271916058e21b8b9e81b3022406e80111a860d240a884d71a6e14dc24680311a824e8405e86ff0bb219f406c8c8b01fe2e7c32983210c6a0bf40b1873d112e1b14072828b2a660b6a0b1c7af02b21bec259959c81ff022406e80111a860f5c4f0822b1845024e04480dd00623504290831907ae00446a1853f017a4e842ec871701be024c090952d29d602845cf8c8b03ae0c844b981fe8127022406e83d70062350418c80111a861a340f880f927421bfc3e687d10ff61fdc0498c8b2c3e5bdc14e8141053e01d403d8c2302d62c240b1860b0385024e04480dd07ae00446a1853f0d1a07c407c80df1a7a1bcc0498241048e2e7c7278b088127022406e83d70022350c29f80df1a7a139c05e80e501260df411b8c228127037404480311a820b444bf93c28063022406e80311a6a147c1eb80111a86218c64580930996138469c835d03e20c5c10385088127022406e80111a860f5c71480310a4e02f40498b9f098e06b42804031811203741eb80111a8600c427b8b9f13d61402018c08901ba34dc1eb80111a86149c29f886309c2139c6458d3902a2158c27d81f12a22021c2318731034e525c253401181ba02240188d3d01fe322c00886d110c6350418c85212a4e2e7c0e680dd011203fc64588631a8200c469e8d372a4e2e7c01793fd033a4a4c8d0403182de022406e80ff19160f5c4318d411a6e20b4018416f8112037407f8c8b02e603740448199173e06041eb84e11a7214e4273815101fe322c00886d10a461eb4a63952d005e34d431587cd089245242a093fb279e46840f88701034e144c1e7816f081211dc0cd416fa6fa05ba0d3c4671375066e54092eb06e2145a0ccc0dd01120f5c2708d390a72139c0a880ff191600bc0cd80dd01120f5c2708d3903024fb46a08521063214e426580ff1916004436885230ee2231446388c911961f3c8a587c90f6e53b408f94f7299634d407280a10c56112431695231a6e102c6118b090782030433c952107c6201a0c0c08901ba03fc64580110da234f40c08b9f0332350418c8521034e073646287cf2296047ca7b94cb01ca02843159523048e2c220d3c0dd011206045cf83d709c234e42738151005e14e407f8c8b03374fec9e7852b2341066606e808901fe218c645418181ba022469e80ff1916549c0b9c8631a8103fe00886d1011203741eb852301fe139c27081511a721b6407587051a82503c3c283250c562e7c053808d0f9a1f4c8a4883d1a6e380469a891b230634f207fc0110da20374044877107ae03fc6a085411a6e14ec0c08d3d086609045cf832522ee24f41a88d3529e618ac0b941818a760044368808901ba0f5c29187712a1e15943c28d3529e6108431593b702e7147c1e1887a81ff004406e808907ae1b640a880ff1a6e00c40cc8d3902e6035c69e41738a76037404495270cce10cc5cf94eb01d61f343e8914911461f249fe91832342022406e83d706821504151841d017e04a445280f32ce62c2207fc1f10666004436c81510a4203740448d370062066469c87130b8900c629d852100221b4404480dd07ae148c3b88d3529e644e41e187d30fae13f441e845728320f7a008c0dd011200c46a080ff0eea0f5c291878f0a820044270845b0a2601340c084ed02e6322a0c0c45b09c21be419193ef09b20fbc1a841738022022406e83d709c200c46a0804d03e203fc0a88311050213ac1998504809b04142f995a08023022406e80311a8203fc0a88d3910c6322c18880eb09ae1c1429c8010806303740448173030200c40cc8d390a72148418c8877009a598445a88bd03e22e7c8a487b9011203741eb854101be34f4a7594171916093c6114199811203741eb845b11fa526c15488c5033900c60c08173011203741eb8523005e066469c853d08b65984ad58b9f01ca0cfc8a6848306e211b448b83cf00620e0c9fb419981ba21dc45a9149005e) (ReplayFast.packedGroup 6 0xe9c008416da4ea116c4f34169812e512c0aa41638e32130a03ec07d0021054e441801081c30384b344151814e2f3209ec243027904fe09f8ac3047a2c2a09fc23b04862e8209ec247045e30b209ac1dd0cd219aa05bc0b7002104c695681a8824f46f4967821a82430ddc008411f858e1b4400b831101d6046c3e887c90c1a1db405dc4cb10e20042011c023066e005c18880eb0426046c3e887f70f9202e40ca807b288a044413480f3049602ec16480f181d209f205dcfa71dfa0ad415c95d12c61008e00b831101d6084c08d87cd114602ec078802305ca097ca9c8167034a11a415283048047005c07580bb01e20c44109811b0fae22fc08f94330046088a08fc231047e04560b3813081e309f422582170826585422c40bb802e0c440758213017503b610b80e9802e03ac18880bb82361f443e480ba80e708ec19e4043808601ca057c48508c9010e25a831d008603a405781ee81d3010cb9d801725a2119418e801725a208bcb02823e815f08bcb02821680e7005c07580af2e661f443e4807301771dcc00840af8a2a148428f816d08a901ce25a804303de01cc163822f042d01ce25a827301d1011e50196f503f5010e18e8337002e03ac01981d304da01cc3f480af003a280c0fd80430606050403d824b2dda148411f401d83a6193400e80c30951010e0e9831d234e280c0fd88152c4613d4021827501e23c9200bc033025a005c194804701760064076825d03a601cc13d807b022902be32980ae822b074c039803304da0e1c0e984b5063a144415389d7014238b4add82750c560a5440a40ed806604b405d8047063a5814117827a8177005c019844306660cc41c0825d0167540c00c4047802e00cc00c804708860ccc19883812a060972023c033078e0d4c02382f300660f1c096822b04ba01ce17893b0808f00cc1e3812d2c0a0d4a00bc033025a005c1c3831f00321a5c0c9960504f608ec9ed83c6802f00640198073078e011c1c0801704ba0c640ed853b018219e444483c50ca6280c05988c90f6e00442168883083604d41df40b384ba4f9c1c040738066005c115825c808f00cc00b825d03b6030402383c5015201cc00840478066005c12e822b078e14a4019801704ba04b400c81db0182151c900867d0d0219949d087770efa0c74329801100e602840fe81ff008e1f3c47680e5045e09ec00d81530b22493c445890880e703b4a7b40479086194c01981db018207f40088883045e0efc13d81530add005e00c8047025a00cca81838103b614ec0e9831d0676462446287970f2a199437f93d5043a030c00b83f108860eec9e9894b077e04940938715041e1322023c0330032011ca818380808f00cc1e3835300660f1c00c952d0fae22fc3e69149025a148418c878f0f0218ac0ed853b0f2e1e5433286ff126a0fc4ae483ba804703ac008812d0622046c3e887c90ee61f4c41e80470046112c11581ef00e602ac0ec40738d2e064c22c82c704dd011e01980eb01de183401980eb002201f409682d3038e071492980472b9201cc05d80b90165011e92981f72486011c26e40ef8c6204547d74023ae7603ac077808d0fa21f243b98023045607ba08ad6cf10f1008e19c802302f60b1c178821b05e658e2077c0eb067a09f4a7593b90ee502ee075803300fa17a4077812d022a5cec45680b30192029c05d8305067a049409394eb08d61f343e883c1079a228c3e482510ee60554391827c822b3ca479383971e59040e12f83c707920cf2073c3ed08d502ee78d89fd1e2502ce77f8f01072e3c1a051c34523ae068c11a838d296901de977828480b31cec05d82af048608f403b8aca8047540c34b81930efa02cc02c80c5068a028c01187e3239e216c11a838d006615c40c582d9038614a422d816924a6011c24440238d2e064c019852901ce1cec01140e78efa039c26583f10776148403e80ffa7ca03acaa440a38d2e064c3be80b300b2031408a80a30e761864045808510f203fc01f82cd249e040a08ac0c5068a08d41c681a305fa0bcc9f5808b10f24bcc07f82870316040e22d888681471a5c0c980a300b103fe01982d6814700cc0118545024a523203fc1d925a2076a011c77d02aa008c051807e81fb126410b40ed8f821fe2073c45b0a8a258c25f8a870ebd02ce0738059018a02cc3f191cf052e022a059c0b301ce01640628085007e1012073c0b300b2039c7ae90cb073e4302073c0c5273a1f8c35d40e181a6033c7e240bba192034c7ad40b38d2e11240c9877d00b20314a8180b301761514017812500664ac443c88a107d60fa4540818b05362492059c02f1eba033c7e3812707da0fdc45091db123d01fe00f821103b2076c199918480b3016403f812b2e76540c0aa823500461cec051801f04220764ba2842e814713a41bb8005220901fe02c8235068a028c03f82d7039e00cc2a08449025250ec39380b32426238203fc059068a04b42a0844902521f7403f40a381160b6c03f844909d20ba404183f707ea012e02581fc80b3028c070817f068a59dc081821501e603b44f0844900b24bb404292b1007e00f4204864f06d6039c373828c80b31124292817f068a59dc081821501fa151402c8609027e06442308513079e00941b884e328d63d441cf90b281db1a5c0c980332a0603b2051c3452cee03cc34b80a305ae))) (q (ReplayFast.packedGroup 6 0x16400380c3820a063cad08545012b13841c693f680df0164003806f162a025402892d10a322b9a04ac00700b2025455f824513c22c64382877d09ae029ca63852105561eb4173862b0fa204fc8a487b50892218433286b70bce1d3a04ac34103a64b4400e8ae680df04b4186823d04920164003806f00a20d340e9837b16ae4b4447981a080df0c341a0806f06f62b2c0e98749003a2bd2037c9e106822b3c5ad81d325a22be400ed293064255bc00e8a0280b311e42a080590466090c185806f012e02541a1837b15ca2b641718121011601f47b8409580fa24b404582070f3501be23c8abb027a01bc003405988f2001c55d813d00b2025c037c1052b4215041a0852309c24fdc46a845b00da177c396847d14060a1202cc20700fa11e40038abb027a4fb404a8b170a820d04037812901e6016458591392b061f42037c479157604f49f68095162e02fc0378b0b015244e43e987c301aa10a4586406f88f22aec09e8095089212349608315161a4b94037409588f2001c55d813d27da15041a0822f00f630c404a8c25015244e43e987d10f861f24061809704ca035405f812901e60404143834309ce309c04591db040e033e0908f6a8187568405f80d50852309a04ac479000e025404b84e10099025655d813d0ca611e4224899308f215040038341157601ec09e93ed045e30c402c81292b66194c501844901be0d0c06d8c2709ae0f245fd843d040601b4037c12104a23da202ccabb027a194c23c8449000e040407d8993059e17ec04a8904800f01bc003803305a9001e02c800700fa022c7aa80b584ca0944228406f811601641f2800700de0b6c070809525460b6c201406f811601641f2800700fa139c03782d51eaa3d5c11082650352078c02e8f591ea618041c6406f811601641f280070de601bcb5280e080df1bcc13084e700b2001cab2813b00b2001c03e808b040e01bc7b9822104ca030c0ef813e80b3022c00380b505b6016427382d5019e0862037c20720ea089438a91f10eae01ba10cc09702fb081c06bc07d1f0d033e27395650de6148c25e845b138a13c40b98277276e0de4028813f0d6a02a40d640c38e863e0c7a085a1028e1f7c3ed889f110a1b7c2b586c10bee3e143ab8f7e816b01f4b0340b1a6e61abc10f4059889a001e096808b00b2014409e81d3016a185c01782db000e03842a080a301b20ffc04e40078ac602d402c802f0c2e014409e81d30a4a022c2a080a30546030c06280b1000e033cb6b8306816302c41f682190b6d02d620a805900a204f40e9808b0a820d1405182a30186031414080b1000e0b542b1834f016a033c1ea817d01ad0a8e1a296a902510a0602c813d082a01440e980a30a82022c06180c50b6e0a0400382d50ac604941a787a9016a025c06783d50515033e0678323065a0c7a140c059027a16dc20a80510a8214941f683fb1406086622f851281af4f14aba919680b30864151808b0892035c16d857900b10866045844904320b54070865314060f941a8854100fa3d541408f5286a301b403b428183c6073c7ab83ff1ea1086622485332582174410c861505b6083210cc449258214cc2e8808b07ca23f41b380970502086447e8097040e01f4045844907ca04941a880f915f608bc60743519e661d8479a4281840e01f433282330486086456980f9022e1f148a492590ada2b9210cc21905010d361a68b530486359a1a6c249048e2c521a1cae1048608bc617433f9ece075c7b843379f1209a47b3431f819e0c8c7b181db1ed5033e18f80cf066d0c7e0fb81d7063d0cde7af82691ed9033e067801103f63f22196c0cf04da3f2a191cfe7019e3dfa18fcf65019e3f32183c051089e0fd40fe42fd9dfe3c040eb8f0485db0bb4806901303b6406a176c2ed201609a480a42ed83ae07dc80742e99f0e3e240fb8f7085af2c341238d52859b0b347f38fd703ae3f32166c2cd1f96076c7ea42cd83ee09a47e44279890209e411d8468858b00cc3be80af04560f1c1bf827d0db25ad2043c32d0cfa021a15ad2d103dd0ac65738249047a06849f68abc854f2eac9f68d66854701444f08aba853f25e461782371acd04f64d6813c815f02bc0f7429d9ee23e442488f8680a30144121824704762ea2028c0510482092455f405180a22c4a14bcb13161a199c58c429588e2386a146c9010532122a12ac2e504aa2f34124864713c2017212ac2e50a460a34431825506f62f0c29e84e1049601f42608f86851b1bdc5e582e5065e0dec1a68bc30552203a145c90f051642f424d90cc8517124c20f406f840e01ba143c4d72a410a1604d80c6850319fc0bf42758d8a1632138c6550b6a1e12137cde713c2315a0abc52302ad04f6137813d046e2b52137c13d162500461d7801084db0ec40084269875a0042132c4390021094621680108497137c0084221888a004210ac3ab0021083e1d4801084170ed4008420789aa00420ffc3a5002107ee1d1801083ef0e8400841f1873e00420f5c39d0021078e1cd801083bb0e6400841db872e00420ebc3950021073e1c98010839b0ee400841c5876e00420d4c3b30021069e2f7801083470c44b69415181520542093d1d7024d06761a082c483370c4424b41998a7a0ac20cbc3112c3d062e2c1827083030644484417f832216220b9c5a90b61005600a842682df) (q (ReplayFast.packedGroup 6 0x35a2029c0290b4a434a01bc1df02560fca015c24103be01e463680c32c7100a60dc813b037a16940e080290b4a06e402981b3040642a2014c1950b4e16942d581bd00a6017c09d81b92e6e4ddc0c3857123b20704009858f006e00a4893906d211e3ba492f84ad226e168c0f381091fe2412c07392a2805304ec0ca858f0b4a16ac0de805f03724ddc0c380290ae247640e0803700560db440d88250d261ec498385cd226e497c84494e3029641141308014840b173414640379e863cdc7c0803724be44dc48087e7103a0db20e0c0111f1506e60e0813b00a606f42d5858f032a3d1401b8e110fc247740dc836c8383032c014c13b00be4dcc0e08011203e182c029805f040a07040d9838f26e616ac2c7856309d23ffc8028ffb096207a40149026840b4dcc2d29022838304ec02f9373037a16ac2d2858f032a3c341028f1c8277017c9b985a9037a3d9c065901080bf182400c805f037a16a47b390e103f616a4029876500bf070409d805f03ba0044883405f837a16ac2d2858f032a017c79f8f6f040b00dc70887e123ba061c1b642038ac60706101805280bf014c0d981bd0c12075c0e0805f1e9604ec22941c19036014c2d586090b1e061c0e0803706d907060de936d1e81017e0ca805f0d264ea42e48205037a182495c8f8c83731824448418787a6182422780528277158c029410180be0d6a029c053037a16a40804053843216ac0699087032a06f42d4813b0b4a061c2ce87d90d26014a0c3c1b921cd014e0d981bd01a616a430481950382182406985a903660654029909b03ba4282029c053030e4ae410293a92201061e0c390e883833d847b48f4903824ea410292b884330e3c304973724be235400c42038c12114a0fac4b727d107be06188e4838307047b48f49269a3de20e0c1dd030e014c85041b9a1fa07747bb40d384421824069819f84ca0172069c19f0442182412885a50b52108420485ab019a034c87981b917a607a479e934b1ff906e611086090c1616942d48421003209446ee8409014216ac2d391771bbe53dc9e587d70f8e22fc8ba81a109b2083416181551a2203d607c80f4833f16942d585710b1e065410a81cf019a07040dc819f25ea44320e0d08525ea0e3478641b987a600dc70887e123ba0db20cfc2151f15047e08f8ba0833716c4237811b8ae2046c00991d883330f540b6418f892a0b720c5c18b1eba432c0f881c521824a84868418d831e063410a820f1eb1063e85a8f5504da43120c6cf51038a42da0c5cf5d21720854865418783ba085487f417d8caa0dbc13886f50f1616e20bcc2bd1aa904fe09f81cf03e23d9a09fcf71042a438209ed2fd27d21e8a09dd0872e5e00dc7b0411f84aa2f2208dc57306de0f4208ad125038a445a080c10121de445c10a8f8682030404875820b1ecd04060b780111ef903ee075801681eb081c022c07d022d00e62a392010cfa4e8444a8777063a0cec0bc88df001a1ca492086db070a0114181819f007222bc10140e98b064e9cadb40cf85d2033c0fd81ff224903867be81dd2201037e35384c481b70fa423740cf9ee244048858563039a441a007c2cb114a062c0bd800f18ca22ac302897281870bbc95940ab8c864c5204ac2d30c1a494c2c281c1007e4d7203fc213002e03ac188811b0f9a1f4c451883d01d209e404a81f503e611a4055807f03dd025611582e5060a09f415283690349020e115833c80e71a5c0c9823f008601ca03fc2310d2e064c037c11506790166108844101560dfa02bc521002e4f9403f83f10fa620f4023862b01ea112a011c11f00450146109844103720b941268333033607843ea404183e608bc11581f900360c1200ec23b03f202ac1114007825a016402881d3003a150402080070146015c08283e080af001c02c8519011601ec1218097040e015c1e48c8e80a30074020823b04860164003807b00a22de406180970116081c5d180578242094411a8f690ac63daa028d4eb07921f5c45f91751756267c025c207012d0076020823b048e090c00e8051175a218c118807b16f20a9c16e80eb0116092c7928f57115a158c070401d8082091c1218059000e0d040e9806f1ad200746ab807b192e0c44075808300ae53b408d8d4d01421124025840880af355c64b80eb0a820d043e987d10f861f2408c8111099603cc09480bf2a1e353402b842901a9020e31586531a9a53b49e080f480df01640e9800706821dd49f688eb062e0c94a08822d2526096c11c86570c8a18cc0c391d7024a465c0cc919f0575010602c800700de020c0208b170eea02540e993ed11d60c5c949822d2dc62c4c58c82b10cae2c2c188863329da02fc3e682d7052e142a04ac051157e218c11882b1162a03ac03e824b011b55240464041810601bc02c823d0082278404a8acf159a0cbc431823105622b2c18580eb00fa092c11340958082020c0378059000e0d040e993ed167a02544cf84e7012e049c045820700fa033a04ac06f0106016402093ed061627845ae8b59012a0dec04b40418492020c0378059000e01445aa81d3062e08b40c6865b065e0102041c06f00b2020c11f81d306360062037c059000e1df403780db006609ec00c943101d60f7206dc06f000e267c04b84e7011605f2037c06f012e04b404ac059000e5684082854501b60b744d1809481b7) (ReplayFast.packedGroup 6 0x2041c53f000101ee2a0800080ef04ac000406d8892000202cc5650001015e2b0800080a3156c00040478a4a0002020c083000100e606f872f223500d62ac8000806715e4000402593560094b268f38804b043c086902a803f158c000401b8002036421080ce8033039c00040178c2e00a430740058242418a001c6fb04e9000600280030066006400095030036009400b837f006a0c1200bc033002e001400c9503004a007c00d852127ca1f443fb87cd0ede0c6401c824d03ca065a01cc12d00fa00040028019002e006c29093e50fa61f0c012823b014e1f443e4883d01d60ce400180330422016412c82510c1a0b4cb43809501aa03bc17980bf038e028c9ea809d01321ab4265811301e604a428384ff081a22b41418488804b005c00d852127ca1f343b78001000a0064a8183f100060c64218827d035609340f287f28037006434b8001032500160018033025a006434b8279000203ec0c982c500820da401a837f04560092001c001025a00cc002800305b209cc028400380321a5c0c9812d063a0d2c00b80fb0a4253ac19d87d10f92006c023807d016607540e996f7000603cc2a28129018e01b44b8401b80321a5c0c9812d002e53ac3e887c901f60d2c00d80b30005006e00b80190d2e064c29094eb0fae22fc31586d50da21f443e480fb0a8a02ec2f6816d0ec50016002801b0259001600c8051000a006434b81930efa04b401980512a0602bc02b82110182110c189834b088202f401c866506be000a002c145025a01f400c9503006600e4b4884e9000a3e1a02bc033025a005c00c869703261df40289503015e0cc41a593a10072148437f85c500050146096803300321a5c0c9876f063a0cec00b83f1062253ac29081ab08621f343f98333049a050440081c906aa015a00fc0190d2e00040c9801f084600d63b7801701d60c6429094eb049a466c0d187cd0fa61f443e187c9016a014409686d1002e09340758293003208c419d8077084201f405981110232055407984cb2cee00d405f80e1011603541998279014e2004062825f039205944c7840080ef094400c87fb0da2005c075823100f6034c05381a50d2a14a40aa8545017659fc22d84c1080e00543af807d1c3e0ff403b897080f70934456971f086a0b4c07092b506663cac400807b03c2097a069cfc51f560b4c00a92bb00fa3c0a028c0170a420a4c3b7844d042602e431b8050816b005ca7587d10f9203ac14980190462034c226812d06760c7400d8367011601f405a80b31e56044408c815501d203cc265827f2451034e00b94eb0fa21f240758019046214a403e80b302220554079854508b6266a059c07d040e046204dc233093d024609a8986811344b488881f72269020e03f80110eca09b48924011839a0044878407f866e3e1a039c61700524652015c13f005500d6169803480df0f64014861680d708c498a86b50b4e06d4a544061a7da08c489f404380c6034a012c001088d008e86890b903b6430200ed0ef219e441c0ed81bd224900362cb8146800300042a3920b025a1ffca1c80fb006600740068019008601f40028083002e5524a75401d81660002006c465056a0972000c12d00e60004178817b01865812000c06f025a006403f812d003201cc163801d2e7602bc000801701f6001403e81190f8a1f1c8a487cf004653ac0d740018a520d0422d81052b4200346ff89db004a0bfc3bc877b00020ae41c282ac804b568408285450682144c04d83cd00c20094396838500d501ce00c812d008600cc096801d002e03ec18880912e76022403994eb0fa21fdc13586d9042e08ec13e4091803a084c076823b01e1022607e801725a2022419e406f825a010c00c4023866a54ec9f3879503b21c14207401d812241bc00e8023003212d4037402380e6006200ec091096a0244011801d006600644cf883920de059c1038102803b00cc4cf8839068254b400c87d322ae059c41e82f3024e08ec00e81f92372048403e808b04a20f9c79f40238122008c164899f006620e4115827901f6029c03e813101de07cc0908f01115a3ca2011c09100460064234899f08320b243418033078e53ac13c87cd0c1a228c09d95c9060a1994060815280470064109802304f1024600c8109077a024209dc36b03060582084c167000d0186a33819c806f018487780371f0d03860d2822902860e02069c523010a1c9c27084c080bf08840cf402b81c243aa014c02b0052034c865405380c2014a015c5a90c1200ac08484530276473c030805e82773d3c84f8011027504263048453005616a42b881b525ea042409dc5632159042684f81d72145039e2b190ce80c30cfc0fd801121c1017e2b180538f361d9401bc1dd220d00ae30480290b5616a42d3802b02d606fc22985632012018443c8486805705ac30484530c1602fc015803702560a7a01bc0290b4a182430581ef018658e403c402b82d60824029802b017e15c401485ab037e4bd430484530b5216942d39315006e463c95c81ef01860d1c10d96392b22017c1248bad16f21b6484990f70aae444202fcbef2db2068201bc209017e05ac2d585a9043e00dc5b78c6f041a4b440d040378d3a443c87a8bb1212100ae05f80290b56182422985a50b4e182c0f48241047a00dc10f80c3231e24f41a3802b043656440d0963911f6)))) (q (q (ReplayFast.packedGroup 6 0x9947f2409380aa35646a28061099601243a18001006600ac6a892d10f5a323c5d180fb19ca1a4438480f90f8e21444548093022e07fc3a7408d8a3e03fa02ac05500ee018402480970fd601f401584cb005e02c45d180bb1aae218c64780eb011902ee02480012a5a531c3e6862b2292218433286b88163012404b87eb0e86099c6ab92d1191e05e40a7893080c301ec030407fa20e01b60f5912480c3000404a805880ab000401940498092014e00080ec8093012403b8d54809301246f2950304663152024c0491bc6099c11e8bd480930cbc3a38cbd069608f45ea8243167607b46898691020d00764a1810f001b081c0b5400b889e000603e80010212002c000801f027601dc10380970002002c00f800d00a601ec03691df260216a406293f700920acc2e992f90ea205da006c06d294a02f403b8207012e092c000800b003e01ec3068603001a02e489f82fd260203149fb801d00910036006937f00a50076082829a801b01b435881fd23be014a000c00b003e01dc000811d00da2774045806d001a07f4358801c801b477c0dd8134800301b4005801f00ee00049d591df023a04d2000c00b003e01dc036800100aa1abc35680bb0856047418589dd0d2e06dc030800d02a21a14b4889db007e0324176400d811606543a49125220e422c00685c10b2e043c3ed8097110a0dec2fb406181522f2a02ac077003e002c045806d13ba047402a86b10c1a258408d40558d6a0076a588134800301b44ee805700c201540798125242600fc00e82cd0d62000200ec08b00da0072000c23113ba46cc9f78001018601fc058811d840e043c04b40b1836e40045b8407f8496046c0db9001023a2d7a030c23100da1ab405d8061049602a408d405580da277404580bd021e025c02a86b129620b34030842b0fd6054202ac6b5095e06f483c828a803b0184125801c8017002c08792ac8017473c03b806d00fe477c0a6800b03860bec180805502e204aa03fc057003e01dc03d806d00fe1ac416f80b10fc64ddc9b997370baa004c44c81292b42057c17d816d096e0f442c187390c1a2aea058d1cf0161001607c8004833306645d1819b84662da20ccc23d0456309a096c0a30ecd043e057812c816f02dc08780d8832f007c0208193ae6e00da0c7c45b028f04640a3418da6ee00da063c08305f210ec36480c6826b04d4883413b8842033a09bc135220e04ec8704135826e04d20c4c1a9220d04d609a90ee82c7058c12881888317444c89181f11f2105e66aa878f012e05e49e99617065233948ad8c26831301dc0c482651a890626210818901db01ec0764189884213341a58da90fd600cc04b40e78146039a0c3c5bf0bee48944804185803e446a0c1c07b025105d6107906a82e7007c880416384a209946d54159a19643440f590c08297052c8324147815e004204ec0af0166066201cc5d104c500d601a8173039e083c8854035a1d6058c88d402b80ee00e40579737003e00d4045802a8073007c01a808b031a007c051808b006a051c04e82db0682061201ac077003e022c051803505ba062a01ac08b014600d416d818a806b05d401a80af012e11dc23a808b0146094c0c1828f267605640c38165237a00e495595ce8073570401c8b5716a61fac589418781fa4cea0c1c08b05de06140b2c18702ca060c0f88f88830f446c88081ff1ef9061605791bd24be4eb415f4175806a02bc23b84750116028c8ef817505ba0b6c14480b900fa3c2c0c296011f123df48de818383d6059201ac47708ea022c05186170b5218542bd85d1006a477c0c582dd05b6218c14486630d7105d6051808b031500d6051808b0316028c2d486150ba2185c960933b0d7211d423b8467031e0bd401a83fc82e743ac87081eb21e1058e0ed910081e3036c0b940ef87d200ca04cc0990166058c1e6947320620622005c3610166066c078800b001247640ba857108da03ba0bdc81729c505be25d816f0bbe4fa40cd91d9001203c20b7c04707d207d20b5c077012d059e059816c82cb442c0e28f70800b081c002416182c2445c7c381f1220d05860b0820b03f644020b0cf7103c63df20abc5d1002d01fe00f8040802301fc008912504da43ba056c2910159047628f811c8297417c0e7906680eb01d446081c509b5051e16e818c823706dc0fe811e821f0d84017845b01660254289811b06e616c4004810e825b02cc04a84c080d704b4035414582aa13dc318414380f6016209ec0b30a060162098d03502164162096c131035204b2098c13103c605bc86f41318262439209dc269221504de0ed81d7224904d60fb90f08263075c87d412d80d607dc13490da8257087455d410f812a043c005892a824f011c8bd41198166005c03981d08227020c09e406b80d6438c86e81eb21d901ae03590f903b64452035c1cf041e440a000c06b0001018603080008087010c000405380a60002088c2950001021e0438000815702ac000410f82ae0002067c0cf000104263cd8000820709bc00040fd8a66000207dc2e100010126024800081e311ec00040ef89e20002076c92d000103a6184800081cf0adc00040e18716000206fc1370001034e1548000818f4e7c00040c58aee0002060c4d9000102ee0d68000816b453400040b38a7a0002057c4e10001028e27380008133139400040958a46) (q (ReplayFast.packedGroup 6 0xae03b802a80a302540be404f80a6027a012c02516ad012e0128b528007000c5e9404980063442020c00318a500fe0018dde807b000c6ee403b81461daa01bc0a30ed900d6058805e805b000c6f04025800201ec024401da75a197c0c1401380f6049c187401181460074008802501b201ac01f808500c6004a015c8df00950096051801d00220094014c13710a60022012c4210022007405180ce802300449d680088023043c00e80a30022008c059804700b200bc004804109724e0a011c44f016d00763ae87570146498400e8023013a02e4b9b807d0539008e930801181460004008401d803a00a4302819124c21d7406080a30166004407880b4803b028c3ab92610c1a0b4c04b973700f6081c03e801d00be113c043401d808e042402c401780820634004401588b602bc03e824b034e043c08c8f7e801b000c6a94009802a004c00680090132022c0ca8017054206c400e801f026e4bc403392b1004a008c7f6810b1f5d009629790488047008c9c787d90fb61a4c442802521ea09a489540258b7a1a8446d824b215a016c2e44023a10209a4845401d80764b5405d4017802a0034004801700764b5401140178026007c09890ce802b004c00f8009011606f400e90ce802700240458013037a003486593392182073c85c40138012022c006803500ce0214958803d0026432c97881b102b9004e0068009006a019c9588013041e03447e84013801a002401a8067256203447f7400d802e002400992bf007e022c979808525ce019400681bd005600b423b80370026002495f801725e600fc973808500ca022c00681bd005600b40888015015a038c012805e80570024045800d037a00fc97392f3002611d42d9811106e600ac0a28326806f44040c4910a805b00b484290412146405c8888037221500b601681eb2032410c8539121210e00de0bd9204805b44d481090af211a4124a7185cf26c500360098033005a002401f808500ca4b9c979801700264afc04c932d001a11d405c90cb01f200dc0668ff8806f430486b8093212d003600690ce805b002401f808525e6004c012810f260211dc8608015040e01b4071402b81c6081c03f4025808e004c23b8142802f00241508009011606ec97981590027007c00494b1007e026404592f3010a0654009806500ae005c087930123be0dcc0b4820701f216cc8949107215a422c94480890fce1f6c0a494e31fda4a8c823401780124bcc00f896300ae0144004803f010a0194027808b032a4b9c979801f296202640b4801707ee00bc10380f901ee441c8568fed251204cc04787e70f4e036c0169046802f407c24990168013002400f8025002e179c0b280330711005e01285e700120264015826d038a005c875402b8bce05942ef85e30bb63df47c68f4f1f22083c34f8f6708ea3e3c2c9874500aa061a012c009013201f47be8f89004a175c2e885d50ba63d3c7c68f710316104424d829900560654053402580fa3e240048f7d006e04fc0128f70806f01f407a8f88804b028c95480330159005e23b807480130024008c16101ea004400b911b04163e2200bc1cd03523df2008c16101ea04547c34009801200440178099004a11fc06b8207021a02e417480b302de49d2004c00100120dd401b8025128611fc4b180b9040e0324897875700e5002604c801701ca020400487e28103037c00bd1072e6e123400080170e863e1c04c894301021d5c3ae912f225a1b048e782052159037e00080df006e005c0c980b312861d5c93a40df8132037c072c10d1ee1037e98083e9005e0294b9b40999cf60394833800101f603b483580df20ca175400b97370166026445040df81ca419c07e8f3903f6037a07ec0ed01fa41aa076c0e520ce037c13481f7039a03b482f40fb81ca002c83340e581ca03ec83281f11e7203f604581bd20b103ee072842101eb00ccb9b40e581ca417c83581c503d603b679c92f320c903960ba8365084208540a593391e71037e00f90688193126c2489068818f08841288ddc818b00fcb4840c3806a02ee00f8136802b05544318014811b017404681a0815b02b40b540b9812e0f2c0aa40b184a2000a056c1210005029e94492830201024e0bd9288810f3dec7b984911ed1020e03d851280c3065403b800680ab0654015404584960112024c0950056016201cc07302ae553a00bc5d5002d000e03b8093008e015403084cb00921d0c00080391ab2020c03e8033005615546a880df1aae02f49d085210bb219f407f8c8f0006021c672956d0e7a03e407a818108ba225c3e380e50f9e221ca9683ef2a662e8a043c0830002021c32080fb005218c40b2403986160184015803927421bfc049950303320124a8180610996000407d80fd134a179c47c40398126015403080490002029c6f392d1047a33045ec8321005618b40a792c1007203f2053c0550161024e049823d015a012405392d100c21d0c05d811f017232a205dc0ad2a06024c0cd80610056540c00080fb134a224a05cc321274202f42ec834900020254019802b0c6a03ec063873c815b012405392d100aa01843a180011b5633043d6803300562f646e981ed0e7602b40b19122814f024c02a80a71bce02c613383f8814f024c02a80a70466040a053d5030126099c11e819a812700046a280931aae099c5d180b9014e) (ReplayFast.packedGroup 5 0x1dc00880a300860d044cf801c800f008c001803d000e0924010823d009e021446f803f12ee017c06e8064804308f403140078046000c01e80770092025c00395390492016c010812f00d5008602d93a10e3a54e41a480bd006a01dc449823300b61474186876f0786199429b832b013a01b444480210f9a1a1c065862b114620dc0148417091e0232003c249004600f402d8007008208cc044802704860092003c05b00ee008c01e832f009626440338007049e07b404d404b8046000c03b803d0092025c29b81cb00b60bac035806d00421d24003862b2a52019a024c8df007e25dc124805b099a01060978092807f237c4cf824900b6019c01f804101260cac4c840418e92019a01fc08f0a3e387201ec43f01d2092411e804e8007008c03b8003007a012c27b803f00820124407800701320b446b24049824609240244041800601043a4897b00aa31f2020c4f7013100fe00184f7007a092414981df007e1d2403382330081012e011803d065e0924038403d849200b4015d53911be028c004807d0fba00ac7c34003847a092400140238046092401e40238492008c043832f00ba012c038c89300b5017603b8078809709240118087009601d429d832f0616196c8bb83250da20d8c03396b301d6250412b809101420504100404b8a7601c403b874905ee08f4033808100ba07b4003402384920c2c03b80b50046203c4218243024628b4025808100fe2294b6a80bf0cca482c0a9809680470924059807500ee1f3caea805b004600c40568056816b08f402e40b3869201dc07080788047007c0114057815e00ea009c01300b100ee0048097275a04840b98056803b025c00e80568053451c0ad817e804700e4014401b8022028c00d8391007500060008022802b000400a408d80020232058c001031d02b600080c6814f000408c409f8002055a03dc07b01cd00e6000803880df000403d806e80e7000403940918002024203cc00100f1026e000809a813b000409c40998002152a049c0011a5d023e0008e0c8113000463840878002382a042c001124502060008d2a80ff0004636407580023822038c001152901b60008c1a80d7000469640698002359a033c001034101960008b9680c700045f7405f80022fc202ec00117d9016e000805c803300642b490c109224362014c029003501060208049049e000a02cc00108b6043c0a3402980e2002200dc0290035015e0908207220d01561a5812305ee203c29c80d3012d011e008973727d200ea021c02f002f01ec02380590012010c33d80db002d014e1a08182800300040048125064e01a41f2401388b6004a026c0af0099))) (q (ReplayFast.packedGroup 4 0xb2002c003001200041858019012e0dec002801f001a00b41a482e30072004c0628164800b000c000830b0496006404b837b000a00740cb801a803b002404592ad0186027c03981bd2a9e42f4090802c800b000c000830b0032025c1bd8371003a4ab490992e72d22014c016800501250076001807d0496042400dc009000e00b41a482e300de036200cc02f014a03bc00480af00b1005e01a8fdd13ba3dca006c25100ad0006001824b00fa0004003800c800300240178095021e02bc22d8083000202c400683e904a23dca000c009015e116c0004013801201bc08980c28023000c11081a7030a4492007c1091ef900263a1800380ee000c0078009000e3552004c0770006003c6aa80690866002422d810f00ae000605380008013000c03b800f1aaa01a4004802f086601dc052805702790026017800f003e004c004400f800601dc051801b005e004400b8021001d005e0068d450016510c03d8d56801f01dc008802f0146003c6ab80510dd6005c09680ab07b5003e03b809700563564008800d0146549c5d1804300c22c340078c2700322314b0e401b803a008c051802f014a0f342ff872302ce006a011c00b0065006600880a3229600c443b86d1008e006401b401d80ee001e128803a8007008c001801d000d00860268016803b) (q (ReplayFast.packedGroup 2 0x4110807d001e000c0008005012e135c0088009000a00e4000808b036a4984039809f049208dc120800b000e309a005c009012e0d1410f82c1232e04945c682af11a100160018009002a00060018001049601f4002803500b6002c28f80a92baa109400b87d30fa21f0c3e480d5008a02fc079800d24e6) (ReplayFast.packedGroup 0 0xee000c002809709ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38381 : (runProg 6 (evenMask 217) (s38381,get4 s38381 0) p38381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h64 h72 h76 h78 h79 h80 h100 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7100,(R u1 Z3 1)⟩,⟨Z1146,(R Z4567 u100 100),Z1146,Z1146⟩,⟨Z1969,(R Z5513 u103 103),Z1969,Z1969⟩,⟨Z2659,Z5865,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z161 12),Z3774,(R (R Z7530 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1350,Z4696,Z1350,Z1350⟩,⟨(R u106 Z2183 106),Z5593,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2818,Z6412,Z2818,Z2818⟩⟩,⟨⟨(R u79 Z555 79),Z4322,(R (R Z7775 u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),(R Z5355 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3002,Z6722,Z3002,Z3002⟩⟩,⟨⟨Z970,Z4449,Z970,Z970⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨(R u113 Z2514 113),(R (R Z5765 u100 100) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),Z6864,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7162 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),(R Z4591 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z5531,Z2030,Z2030⟩,⟨(R u113 Z2713 113),Z6004,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3848,Z7597,Z247⟩,⟨(R Z1385 u28 28),Z4716,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2212,(R Z5613 u100 100),Z2212,Z2212⟩,⟨(R u24 Z2847 24),Z6536,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4352,(R (R Z7816 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5377 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5697,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3032,Z6750,Z3032,Z3032⟩⟩,⟨⟨Z999,Z4471,Z999,Z999⟩,⟨Z1826,Z5455,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R Z5788 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3261 u128 128),Z6896,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R Z7264 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4620,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2047,(R Z5549 u100 100),Z2047,Z2047⟩,⟨Z2764,Z6080,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z310 8),Z3880,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u8 Z310 8)⟩,⟨Z1440,(R Z5317 u100 100),Z1440,Z1440⟩,⟨Z2237,(R Z5631 u103 103),Z2237,Z2237⟩,⟨(R u49 Z2895 49),Z6596,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,Z4374,Z883,Z883⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5403,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5715 u100 100),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3051,Z6799,Z3051,Z3051⟩⟩,⟨⟨(R Z1037 u88 88),Z4508,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,(R Z5473 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z5812,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3393,Z6966,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,Z7362,(R u65 Z115 65)⟩,⟨Z1307,Z4675,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5575,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,Z6164,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),(R Z4274 u100 100),(R (R Z7740 u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z5337,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2269 106),(R Z5653 u100 100),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u106 Z2975 106),Z6660,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z930,Z4412,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z5742,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3098,Z6840,Z3098,Z3098⟩⟩,⟨⟨(R u24 Z1096 24),Z4536,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1947,Z5497,Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z5834 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,Z7011,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R (R Z7127 u28 28) u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u24 Z1154 24),(R Z4573 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,Z5518,Z1973,Z1973⟩,⟨Z2667,Z5869,Z2667,Z2667⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3799,Z7547,(R (R Z191 u76 76) u100 100)⟩,⟨Z1355,Z4702,Z1355,Z1355⟩,⟨(R u106 Z2187 106),Z5597,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2831,Z6432,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z567 12),(R Z4330 u100 100),Z7784,(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),(R Z5363 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,Z6729,Z3009,Z3009⟩⟩,⟨⟨Z981,Z4453,Z981,Z981⟩,⟨(R (R Z1812 u100 100) u103 103),Z5441,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2518 113),(R Z5775 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7185,(R u1 Z38 1)⟩,⟨(R u24 Z1203 24),Z4602,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2034 8),Z5536,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2731,Z6020,Z2731,Z2731⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3859,Z7613,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1393,Z4722,Z1393,Z1393⟩,⟨Z2217,(R Z5617 u103 103),Z2217,Z2217⟩,⟨(R u24 Z2859 24),Z6552,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4358,(R (R Z7826 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1553,(R Z5381 u100 100),Z1553,Z1553⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5701,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3037,Z6755,Z3037,Z3037⟩⟩,⟨⟨(R u24 Z1008 24),Z4478,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1830,Z5460,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R Z5793 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,Z6907,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R (R Z7282 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z4631 u103 103),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2070,Z5554,Z2070,Z2070⟩,⟨Z2771,Z6096,Z2771,Z2771⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3884,(R Z7710 u28 28),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1446,Z5323,Z1446,Z1446⟩,⟨Z2241,Z5641,Z2241,Z2241⟩,⟨(R u113 Z2933 113),Z6612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,(R Z4383 u100 100),Z906,Z906⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5407,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2435,Z5721,Z2435,Z2435⟩,⟨Z3066,Z6810,Z3066,Z3066⟩⟩,⟨⟨Z1042,(R Z4514 u100 100),Z1042,Z1042⟩,⟨(R u45 Z1886 45),Z5478,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,Z6992,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R (R Z7382 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1330 u28 28),Z4680,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2165 106),Z5579,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2796,Z6212,Z2796,Z2796⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4289,Z7744,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1477 29),(R Z5342 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5659,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2983,Z6680,Z2983,Z2983⟩⟩,⟨⟨Z934,Z4426,Z934,Z934⟩,⟨Z1735,(R Z5423 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z5748,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3102,Z6848,Z3102,Z3102⟩⟩,⟨⟨(R u24 Z1108 24),Z4543,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨Z2640,Z5853,Z2640,Z2640⟩,⟨Z3505,Z7017,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7136 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1167,(R Z4579 u100 100),Z1167,Z1167⟩,⟨Z1983,(R Z5522 u100 100),Z1983,Z1983⟩,⟨Z2676,Z5956,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R (R Z7563 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1359,Z4707,Z1359,Z1359⟩,⟨Z2197,Z5602,Z2197,Z2197⟩,⟨(R Z2837 u103 103),(R (R Z6448 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4336,(R (R Z7795 u64 64) u128 128),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5368,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2325 109),(R Z5683 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,(R Z6737 u28 28),Z3017,Z3017⟩⟩,⟨⟨Z986,Z4458,Z986,Z986⟩,⟨(R Z1817 u103 103),Z5445,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z5780 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R Z7240 u28 28),(R u1 Z42 1)⟩,⟨(R u24 Z1208 24),Z4608,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u8 Z2039 8),Z5540,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2748,Z6036,Z2748,Z2748⟩⟩,⟨⟨Z292,Z3866,(R (R Z7629 u64 64) u128 128),Z292⟩,⟨Z1402,Z4727,Z1402,Z1402⟩,⟨Z2223,Z5622,Z2223,Z2223⟩,⟨Z2878,(R (R Z6567 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4364,(R (R Z7836 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5387,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5705,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R (R Z6763 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z1023,Z4492,Z1023,Z1023⟩,⟨Z1834,(R Z5464 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z5804,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R (R Z6931 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,Z7330,(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R Z4639 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5561 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2775,Z6120,Z2775,Z2775⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3963,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1454,Z5327,Z1454,Z1454⟩,⟨(R u12 Z2249 12),Z5645,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2946,(R (R Z6628 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z921,Z4397,Z921,Z921⟩,⟨(R u80 Z1644 80),Z5411,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5726 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,(R Z6829 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z1065,(R Z4523 u103 103),Z1065,Z1065⟩,⟨(R Z1920 u103 103),(R Z5483 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),(R Z5826 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z7000 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7490 u28 28),(R u65 Z129 65)⟩,⟨Z1337,Z4686,Z1337,Z1337⟩,⟨(R u106 Z2174 106),Z5583,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2803,Z6256,Z2803,Z2803⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4306,(R (R Z7758 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5347,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R (R Z6700 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z954,(R Z4430 u100 100),Z954,Z954⟩,⟨(R u106 Z1756 106),Z5428,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2506 113),(R Z5755 u100 100),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6855 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1128,Z4550,Z1128,Z1128⟩,⟨Z1957,Z5505,Z1957,Z1957⟩,⟨Z2646,Z5857,Z2646,Z2646⟩,⟨Z3540,Z7028,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7151 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1194,(R Z4584 u100 100),Z1194,Z1194⟩,⟨Z1999,Z5527,Z1999,Z1999⟩,⟨(R Z2680 u100 100),(R Z5988 u28 28),(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7588,(R u65 Z232 65)⟩,⟨Z1380,Z4711,Z1380,Z1380⟩,⟨Z2204,Z5607,Z2204,Z2204⟩,⟨Z2841,(R Z6516 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4346,Z7803,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5372,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2332 45),Z5693,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z6741,Z3028,Z3028⟩⟩,⟨⟨Z992,Z4466,Z992,Z992⟩,⟨Z1822,Z5451,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z5784 u100 100),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,Z6891,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7249,(R u65 Z62 65)⟩,⟨(R u24 Z1212 24),Z4615,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2043 8),(R Z5545 u100 100),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2754,Z6064,Z2754,Z2754⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3875,(R (R (R Z7696 u28 28) u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1409,Z4732,Z1409,Z1409⟩,⟨Z2230,(R Z5627 u103 103),Z2230,Z2230⟩,⟨(R (R Z2890 u88 88) u128 128),Z6580,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4368,(R (R Z7851 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5392 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z5711 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,(R (R Z6778 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z1030,Z4500,Z1030,Z1030⟩,⟨Z1838,(R Z5469 u100 100),Z1838,Z1838⟩,⟨Z2574,Z5808,Z2574,Z2574⟩,⟨Z3337,(R (R Z6958 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R Z4644 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2107 u42 42),(R Z5565 u103 103),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2779,Z6140,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4260,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R Z1463 u76 76),(R Z5332 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2259,Z5649,Z2259,Z2259⟩,⟨Z2959,Z6644,Z2959,Z2959⟩⟩,⟨⟨Z926,Z4406,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5415,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),(R Z5731 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3088,(R Z6833 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z5487 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z5830 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z7004,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3767,(R Z7516 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1346,Z4691,Z1346,Z1346⟩,⟨(R u106 Z2178 106),(R Z5588 u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2807,Z6280,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z522 12),Z4314,Z7769,(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),Z5351,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z5669 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2991 106),Z6713,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z962,Z4436,Z962,Z962⟩,⟨Z1772,Z5432,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z5759 u100 100),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6859,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4556 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1965,Z5509,Z1965,Z1965⟩,⟨Z2651,Z5861,Z2651,Z2651⟩,⟨Z3569,(R (R Z7052 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7101,(R u1 Z5 1)⟩,⟨(R Z1147 u88 88),(R Z4568 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,Z5515,Z1970,Z1970⟩,⟨Z2661,Z5866,Z2661,Z2661⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3793,Z7533,(R (R Z188 u72 72) u76 76)⟩,⟨Z1351,Z4699,Z1351,Z1351⟩,⟨(R u106 Z2184 106),Z5594,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2820,Z6420,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z556 79),Z4326,Z7776,(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5357,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z5675,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3003,Z6723,Z3003,Z3003⟩⟩,⟨⟨Z971,Z4450,Z971,Z971⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R Z5766 u100 100) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3183,Z6866,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7166 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),(R Z4592 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,(R Z5532 u100 100),Z2031,Z2031⟩,⟨(R u113 Z2714 113),Z6008,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3854,(R (R Z7604 u64 64) u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1388,Z4718,Z1388,Z1388⟩,⟨Z2213,(R Z5614 u100 100),Z2213,Z2213⟩,⟨Z2852,Z6540,Z2852,Z2852⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4353,(R (R Z7817 u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),(R Z5378 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5698,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3033,Z6751,Z3033,Z3033⟩⟩,⟨⟨(R u24 Z1001 24),Z4472,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1827,(R Z5456 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R Z5790 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3263,(R (R Z6900 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R (R Z7271 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4625 u103 103),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2048 8),(R Z5550 u100 100),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2768,Z6084,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R Z7705 u28 28),(R u79 Z340 79)⟩,⟨Z1441,Z5318,Z1441,Z1441⟩,⟨Z2238,Z5638,Z2238,Z2238⟩,⟨(R u49 Z2901 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5404,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),(R Z5716 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z6801,Z3052,Z3052⟩⟩,⟨⟨(R Z1038 u88 88),Z4510,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),Z5475,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),Z5813,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,(R (R Z6970 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7363,(R u65 Z116 65)⟩,⟨Z1327,Z4676,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5576,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2785,(R (R Z6168 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z455 u77 77),(R Z4276 u100 100),Z7741,(R Z455 u77 77)⟩,⟨(R u29 Z1472 29),Z5338,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2271 106),Z5654,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z2978 106),Z6664,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z931,Z4414,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2479 80),Z5743,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3099 u128 128),Z6841,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u24 Z1099 24),Z4538,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1948,Z5498,Z1948,Z1948⟩,⟨(R u113 Z2617 113),(R Z5835 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7014,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7128,(R u65 Z20 65)⟩,⟨(R u24 Z1155 24),(R Z4575 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z5519,Z1974,Z1974⟩,⟨Z2669,Z5870,Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3810,(R (R Z7551 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1356,Z4703,Z1356,Z1356⟩,⟨(R u106 Z2188 106),(R Z5598 u100 100),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2834 u103 103),Z6436,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4332 u100 100),(R (R Z7786 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5364,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2320 109),Z5679,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,(R (R Z6730 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z983,Z4454,Z983,Z983⟩,⟨(R (R Z1813 u100 100) u103 103),Z5442,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2519 113),(R Z5776 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7187 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4603,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2036,Z5537,Z2036,Z2036⟩,⟨Z2734,Z6024,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z263 8),Z3860,Z7614,(R u8 Z263 8)⟩,⟨Z1394,Z4723,Z1394,Z1394⟩,⟨Z2219,Z5619,Z2219,Z2219⟩,⟨Z2867,Z6556,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4359,(R (R Z7829 u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1554 29),Z5384,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5702,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3038,Z6756,Z3038,Z3038⟩⟩,⟨⟨Z1017,Z4480,Z1017,Z1017⟩,⟨Z1831,Z5461,Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R Z5795 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z6909,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7284,(R u65 Z71 65)⟩,⟨Z1254,(R Z4632 u103 103),Z1254,Z1254⟩,⟨(R (R Z2077 u100 100) u103 103),Z5555,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2772,(R (R Z6099 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3885,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1448,Z5324,Z1448,Z1448⟩,⟨Z2242,Z5642,Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,(R Z4384 u100 100),Z907,Z907⟩,⟨Z1606,Z5408,Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z5722,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6811,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4515 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1894,Z5479,Z1894,Z1894⟩,⟨(R u49 Z2589 49),(R Z5823 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3439,Z6994,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R (R Z7387 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1333 u28 28),Z4682,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2166 106),Z5580,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2797,Z6216,Z2797,Z2797⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4290,(R (R Z7747 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1479 29),Z5343,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),Z5660,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2984 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z936,Z4427,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5425,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2496 49),Z5749,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3103 u128 128),Z6849,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u24 Z1111 24),Z4544,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1953,Z5502,Z1953,Z1953⟩,⟨Z2642,Z5854,Z2642,Z2642⟩,⟨Z3506,Z7020,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z7138,(R u65 Z24 65)⟩,⟨Z1174,(R Z4580 u100 100),Z1174,Z1174⟩,⟨Z1984,Z5523,Z1984,Z1984⟩,⟨(R Z2677 u100 100),Z5960,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R Z218 u13 13),Z3817,(R (R Z7565 u64 64) u128 128),(R Z218 u13 13)⟩,⟨Z1360,Z4708,Z1360,Z1360⟩,⟨Z2198,Z5604,Z2198,Z2198⟩,⟨(R Z2838 u103 103),(R Z6496 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4338 u103 103),(R (R Z7796 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5369,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5684 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3018,Z6738,Z3018,Z3018⟩⟩,⟨⟨Z988,Z4459,Z988,Z988⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R Z5781 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3233 u64 64),Z6885,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7241 u28 28),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4611,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2040 8),Z5541,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2749,Z6040,Z2749,Z2749⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3868,(R Z7688 u28 28),(R (R Z294 u72 72) u78 78)⟩,⟨Z1406,Z4728,Z1406,Z1406⟩,⟨Z2224,Z5623,Z2224,Z2224⟩,⟨(R Z2887 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4365,(R (R Z7839 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5388,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2384 45),Z5707,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3044,(R Z6768 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z1024,Z4496,Z1024,Z1024⟩,⟨Z1835,(R (R Z5465 u100 100) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2556 113),Z5805,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3331,Z6946,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z7344 u28 28),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z4640 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5562 u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2776,(R Z6128 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4254,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1457,Z5328,Z1457,Z1457⟩,⟨Z2250,Z5646,Z2250,Z2250⟩,⟨Z2947,Z6632,Z2947,Z2947⟩⟩,⟨⟨Z922,Z4402,Z922,Z922⟩,⟨(R (R Z1654 u88 88) u128 128),Z5412,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5728 u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3082,(R Z6830 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4524 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5484 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R Z5827 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z7001,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7492,(R u65 Z130 65)⟩,⟨Z1341,Z4687,Z1341,Z1341⟩,⟨(R u106 Z2175 106),Z5584,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2804,Z6260,Z2804,Z2804⟩⟩,⟨⟨Z512,Z4308,(R (R Z7762 u64 64) u128 128),Z512⟩,⟨(R u93 Z1486 93),Z5348,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z5666 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2988 106),Z6704,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z957,(R Z4431 u100 100),Z957,Z957⟩,⟨(R Z1761 u100 100),Z5429,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2507 113),(R Z5756 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6856,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1138,Z4551,Z1138,Z1138⟩,⟨Z1960,Z5506,Z1960,Z1960⟩,⟨Z2647,Z5858,Z2647,Z2647⟩,⟨Z3563,(R (R Z7030 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z7152,(R u65 Z28 65)⟩,⟨(R Z1195 u88 88),(R Z4586 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,Z5528,Z2001,Z2001⟩,⟨(R u49 Z2682 49),Z5992,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7589,(R u65 Z233 65)⟩,⟨(R Z1382 u28 28),Z4712,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2209,(R Z5608 u100 100),Z2209,Z2209⟩,⟨Z2843,(R Z6520 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4349,(R (R Z7807 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5373 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5694,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3029,Z6742,Z3029,Z3029⟩⟩,⟨⟨Z993,Z4467,Z993,Z993⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R Z5785 u100 100),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3258 u128 128),Z6892,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R Z7256 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4616,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2044,(R Z5546 u100 100),Z2044,Z2044⟩,⟨Z2757,Z6068,Z2757,Z2757⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z7697 u28 28),(R Z298 u78 78)⟩,⟨Z1410,Z5313,Z1410,Z1410⟩,⟨Z2232,(R Z5628 u103 103),Z2232,Z2232⟩,⟨(R (R Z2891 u88 88) u128 128),Z6584,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4369,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5394 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2396 45),(R Z5712 u100 100),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3048,(R Z6795 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z1031,Z4502,Z1031,Z1031⟩,⟨Z1840,(R Z5470 u100 100),Z1840,Z1840⟩,⟨Z2575,Z5809,Z2575,Z2575⟩,⟨Z3339,Z6961,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z7353,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R Z4646 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5572,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2780,Z6148,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4262,Z7733,(R u65 Z440 65)⟩,⟨(R Z1464 u76 76),Z5334,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u12 Z2260 12),Z5650,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2961,(R (R Z6651 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨Z927,Z4407,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),Z5739,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3092,(R Z6837 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z5831 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R (R Z7008 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3769,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1347,Z4692,Z1347,Z1347⟩,⟨(R u106 Z2179 106),Z5589,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2810,(R (R Z6292 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u79 Z550 79),Z4316,Z7770,(R u79 Z550 79)⟩,⟨(R u93 Z1492 93),Z5352,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2309 45),(R Z5670 u100 100),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u106 Z2992 106),Z6714,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z967,(R Z4437 u103 103),Z967,Z967⟩,⟨Z1782,(R Z5433 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R Z5760 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6861,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4559 u100 100) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1966,Z5510,Z1966,Z1966⟩,⟨Z2652,Z5862,Z2652,Z2652⟩,⟨Z3572,(R (R Z7067 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R (R Z7106 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1148,(R Z4571 u100 100),Z1148,Z1148⟩,⟨Z1971,Z5516,Z1971,Z1971⟩,⟨Z2663,Z5867,Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3794,(R (R Z7538 u64 64) u128 128),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1353,Z4700,Z1353,Z1353⟩,⟨(R u106 Z2185 106),Z5595,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2822,Z6424,Z2822,Z2822⟩⟩,⟨⟨(R u79 Z557 79),Z4327,Z7780,(R u79 Z557 79)⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,Z6724,Z3005,Z3005⟩⟩,⟨⟨Z979,Z4451,Z979,Z979⟩,⟨Z1791,Z5439,Z1791,Z1791⟩,⟨(R u113 Z2516 113),(R (R Z5767 u100 100) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),Z6867,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7169 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1200,Z4597,Z1200,Z1200⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3857,Z7606,(R u14 (R u8 Z258 8) 14)⟩,⟨Z1390,Z4719,Z1390,Z1390⟩,⟨Z2214,(R Z5615 u100 100),Z2214,Z2214⟩,⟨(R u24 Z2853 24),Z6544,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4354,(R (R Z7822 u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1535 93),(R Z5379 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z5699,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,(R Z6753 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4475 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,Z5458,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R Z5791 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,Z6903,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3683,Z7273,(R u65 Z68 65)⟩,⟨(R u24 Z1219 24),(R Z4626 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u8 Z2049 8),(R Z5551 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2769,Z6088,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R Z7706 u28 28),(R u79 Z343 79)⟩,⟨Z1443,Z5321,Z1443,Z1443⟩,⟨Z2239,Z5639,Z2239,Z2239⟩,⟨(R u113 Z2921 113),Z6604,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5405,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5717 u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3054,(R (R Z6805 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z1040 u88 88),Z4511,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1880 45),Z5476,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),Z5814,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3432,(R Z6984 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R (R Z7369 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),Z4677,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),Z5577,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6179,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4278,Z7742,Z459⟩,⟨(R u29 Z1473 29),Z5339,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2274,(R Z5655 u103 103),Z2274,Z2274⟩,⟨Z2979,(R (R Z6672 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨Z1712,(R Z5421 u100 100),Z1712,Z1712⟩,⟨(R Z2482 u128 128),Z5745,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3100 u128 128),Z6842,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1102,Z4539,Z1102,Z1102⟩,⟨Z1949,Z5499,Z1949,Z1949⟩,⟨Z2626,(R Z5836 u103 103),Z2626,Z2626⟩,⟨Z3498,(R (R Z7015 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7130,(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),(R Z4576 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1975,Z5520,Z1975,Z1975⟩,⟨Z2672,Z5871,Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3811,(R (R Z7556 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1357,Z4704,Z1357,Z1357⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z2835,Z6440,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z574 12),Z4333,(R (R Z7790 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1504 29),(R Z5365 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z5681 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3012,Z6734,Z3012,Z3012⟩⟩,⟨⟨Z984,Z4455,Z984,Z984⟩,⟨(R (R Z1814 u100 100) u103 103),Z5443,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),(R Z5777 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(R (R Z6880 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7212,(R u1 Z40 1)⟩,⟨(R u24 Z1205 24),Z4604,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u8 Z2037 8),Z5538,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2742,(R (R Z6028 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z267 14),Z3861,(R (R Z7617 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1395,Z4724,Z1395,Z1395⟩,⟨Z2220,Z5620,Z2220,Z2220⟩,⟨Z2869,Z6560,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4360,(R (R Z7831 u64 64) u128 128),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5385,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z5703,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,Z6758,Z3041,Z3041⟩⟩,⟨⟨Z1018,(R Z4484 u103 103),Z1018,Z1018⟩,⟨Z1832,Z5462,Z1832,Z1832⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3706,Z7311,Z87⟩,⟨(R u29 Z1255 29),(R Z4635 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5558,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2773,(R (R Z6100 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3886,(R Z7716 u28 28),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1450,Z5325,Z1450,Z1450⟩,⟨Z2247,Z5643,Z2247,Z2247⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,Z4387,Z908,Z908⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5409,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2457 u16 16),Z5723,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3076 u28 28),Z6812,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u29 Z1056 29),Z4519,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),Z5480,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R Z5824 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7389,(R u65 Z127 65)⟩,⟨Z1335,Z4683,Z1335,Z1335⟩,⟨(R u106 Z2170 106),Z5581,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2801,Z6220,Z2801,Z2801⟩⟩,⟨⟨(R u106 Z495 106),Z4294,Z7748,(R u106 Z495 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5344 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2298 45),Z5662,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2985,Z6692,Z2985,Z2985⟩⟩,⟨⟨Z941,Z4428,Z941,Z941⟩,⟨(R Z1737 u42 42),Z5426,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2499 49),Z5751,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3104 u128 128),Z6850,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1114,Z4546,Z1114,Z1114⟩,⟨Z1954,Z5503,Z1954,Z1954⟩,⟨Z2644,Z5855,Z2644,Z2644⟩,⟨Z3525,(R (R Z7021 u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7139,(R u65 Z25 65)⟩,⟨Z1190,(R Z4582 u100 100),Z1190,Z1190⟩,⟨Z1996,(R Z5524 u103 103),Z1996,Z1996⟩,⟨(R Z2678 u100 100),Z5968,(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7582 u28 28),(R u65 Z221 65)⟩,⟨Z1374,Z4709,Z1374,Z1374⟩,⟨Z2199,Z5605,Z2199,Z2199⟩,⟨(R Z2839 u103 103),(R Z6508 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4340 u103 103),Z7797,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5370,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,(R Z5685 u103 103),Z2329,Z2329⟩,⟨Z3023,Z6739,Z3023,Z3023⟩⟩,⟨⟨Z989,Z4462,Z989,Z989⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z5782 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),Z6887,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R (R (R Z7247 u28 28) u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 Z1210 24),Z4612,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2041,(R Z5542 u100 100),Z2041,Z2041⟩,⟨Z2750,Z6052,Z2750,Z2750⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3873,(R Z7689 u28 28),(R (R Z295 u72 72) u78 78)⟩,⟨Z1407,Z4730,Z1407,Z1407⟩,⟨Z2225,Z5624,Z2225,Z2225⟩,⟨(R (R Z2888 u88 88) u128 128),Z6572,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4366,(R (R Z7841 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5389,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z5708 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3045,Z6772,Z3045,Z3045⟩⟩,⟨⟨Z1025,Z4498,Z1025,Z1025⟩,⟨Z1836,(R Z5467 u100 100),Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z5806,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,Z6952,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R Z7346 u28 28),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z4642 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5563 u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2777,Z6132,Z2777,Z2777⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4255,(R (R (R Z7729 u28 28) u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1460 u76 76),Z5329,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u12 Z2251 12),Z5647,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2950,Z6636,Z2950,Z2950⟩⟩,⟨⟨Z923,Z4403,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5413,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5729 u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3086,(R Z6831 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1076 93),Z4529,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z5485 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z5828 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,Z7002,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7494,Z141⟩,⟨Z1344,Z4688,Z1344,Z1344⟩,⟨(R u106 Z2176 106),Z5585,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2805,Z6268,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z515 12),Z4310,(R (R Z7765 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u93 Z1488 93),Z5349,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R Z5667 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2989 106),(R (R Z6708 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z959,(R Z4432 u100 100),Z959,Z959⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z5757 u100 100),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6857,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1139,Z4552,Z1139,Z1139⟩,⟨Z1962,Z5507,Z1962,Z1962⟩,⟨Z2649,Z5859,Z2649,Z2649⟩,⟨Z3564,(R (R Z7036 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z7154,(R u65 Z29 65)⟩,⟨(R Z1196 u88 88),(R Z4587 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2002,Z5529,Z2002,Z2002⟩,⟨(R u49 Z2688 49),Z5996,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,Z7591,(R u65 Z239 65)⟩,⟨(R Z1383 u28 28),Z4714,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2210,(R (R Z5609 u100 100) u103 103),Z2210,Z2210⟩,⟨(R u24 Z2844 24),(R Z6524 u28 28),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4350,(R (R Z7811 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5695,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,Z6743,Z3030,Z3030⟩⟩,⟨⟨(R u24 Z995 24),Z4468,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R Z5786 u100 100),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3259 u128 128),Z6893,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7257,(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4618,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2045 8),(R Z5547 u100 100),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2762,Z6072,Z2762,Z2762⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3878,(R Z7698 u28 28),(R (R Z299 u72 72) u78 78)⟩,⟨Z1411,Z5314,Z1411,Z1411⟩,⟨Z2235,(R Z5629 u103 103),Z2235,Z2235⟩,⟨(R (R Z2892 u88 88) u128 128),Z6588,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5395 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),(R Z5713 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z6796,Z3049,Z3049⟩⟩,⟨⟨Z1035,Z4504,Z1035,Z1035⟩,⟨Z1843,(R Z5471 u100 100),Z1843,Z1843⟩,⟨(R u49 Z2576 49),Z5810,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,Z6962,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z7354,(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R Z4647 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5573,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2781,Z6152,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z4270,Z7734,(R u65 Z441 65)⟩,⟨(R Z1465 u76 76),Z5335,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u12 Z2261 12),Z5651,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2967 u42 42),(R (R Z6652 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z928,Z4408,Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5417,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z5740,Z2472,Z2472⟩,⟨Z3093,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1945,Z5495,Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R Z5832 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3771,Z7522,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1348,Z4694,Z1348,Z1348⟩,⟨(R u106 Z2180 106),(R Z5590 u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2815,(R (R Z6400 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u79 Z551 79),Z4318,Z7771,(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),(R Z5353 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5671 u100 100),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2994,(R Z6720 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z968,(R Z4440 u103 103),Z968,Z968⟩,⟨Z1783,Z5434,Z1783,Z1783⟩,⟨(R u113 Z2512 113),(R (R Z5762 u100 100) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R (R Z6862 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4560 u100 100) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R Z5511 u100 100),Z1967,Z1967⟩,⟨Z2653,Z5863,Z2653,Z2653⟩,⟨Z3575,Z7085,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7120 u28 28),(R u1 Z18 1)⟩,⟨(R u24 Z1149 24),(R Z4572 u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1972,Z5517,Z1972,Z1972⟩,⟨Z2665,Z5868,Z2665,Z2665⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3795,(R (R Z7545 u64 64) u128 128),(R (R Z190 u72 72) u100 100)⟩,⟨Z1354,Z4701,Z1354,Z1354⟩,⟨(R u106 Z2186 106),Z5596,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),(R Z4329 u100 100),(R (R Z7781 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z5362,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5677,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,Z6725,Z3006,Z3006⟩⟩,⟨⟨Z980,Z4452,Z980,Z980⟩,⟨Z1811,Z5440,Z1811,Z1811⟩,⟨(R u113 Z2517 113),(R Z5774 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R (R Z6868 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7172 u64 64) u128 128),Z35⟩,⟨(R u24 Z1202 24),Z4599,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2033,(R Z5534 u103 103),Z2033,Z2033⟩,⟨(R u113 Z2720 113),Z6016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3858,(R (R Z7611 u64 64) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1391,Z4720,Z1391,Z1391⟩,⟨Z2215,(R Z5616 u100 100),Z2215,Z2215⟩,⟨(R u24 Z2856 24),Z6548,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4356,Z7824,(R u80 (R u79 Z759 79) 80)⟩,⟨(R Z1552 u78 78),(R Z5380 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2358 109),Z5700,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,Z6754,Z3035,Z3035⟩⟩,⟨⟨Z1005,(R Z4476 u100 100),Z1005,Z1005⟩,⟨Z1829,Z5459,Z1829,Z1829⟩,⟨(R u113 Z2550 113),(R Z5792 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,(R Z6906 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R (R Z7277 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z4627 u103 103),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u8 Z2050 8),Z5553,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2770,Z6092,Z2770,Z2770⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3883,(R Z7707 u28 28),(R (R Z349 u72 72) u103 103)⟩,⟨Z1444,Z5322,Z1444,Z1444⟩,⟨Z2240,Z5640,Z2240,Z2240⟩,⟨(R u113 Z2928 113),Z6608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z905,(R Z4382 u100 100),Z905,Z905⟩,⟨(R u93 Z1594 93),Z5406,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5719,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3060,(R Z6807 u28 28),Z3060,Z3060⟩⟩,⟨⟨(R Z1041 u88 88),Z4512,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1885 45),Z5477,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),Z5815,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R Z7376 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z1329 u28 28),Z4679,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2164 106),Z5578,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2795,(R Z6192 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4280,Z7743,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1476 29),Z5341,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2280 106),Z5657,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2982 106),Z6676,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z933,Z4422,Z933,Z933⟩,⟨(R Z1733 u42 42),Z5422,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2490 49),Z5747,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u24 Z1107 24),Z4542,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1950,Z5500,Z1950,Z1950⟩,⟨Z2628,(R Z5837 u103 103),Z2628,Z2628⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7131,(R u65 Z22 65)⟩,⟨Z1161,(R Z4578 u100 100),Z1161,Z1161⟩,⟨Z1976,Z5521,Z1976,Z1976⟩,⟨(R Z2675 u100 100),Z5872,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,Z7558,(R u1 Z195 1)⟩,⟨Z1358,Z4706,Z1358,Z1358⟩,⟨Z2191,(R Z5600 u103 103),Z2191,Z2191⟩,⟨(R Z2836 u103 103),Z6444,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4334,(R (R Z7793 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u29 Z1505 29),Z5367,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z5682 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,Z6735,Z3016,Z3016⟩⟩,⟨⟨Z985,Z4456,Z985,Z985⟩,⟨(R Z1815 u100 100),(R Z5444 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2522,(R Z5778 u100 100),Z2522,Z2522⟩,⟨Z3211,(R (R Z6882 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7224,(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4607,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2038,Z5539,Z2038,Z2038⟩,⟨Z2743,Z6032,Z2743,Z2743⟩⟩,⟨⟨Z283,Z3864,(R (R Z7622 u64 64) u128 128),Z283⟩,⟨Z1396,Z4726,Z1396,Z1396⟩,⟨Z2222,Z5621,Z2222,Z2222⟩,⟨Z2872,Z6564,Z2872,Z2872⟩⟩,⟨⟨Z830,Z4362,(R (R Z7832 u64 64) u128 128),Z830⟩,⟨(R u29 Z1557 29),Z5386,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z5704,Z2382,Z2382⟩,⟨Z3042,Z6761,Z3042,Z3042⟩⟩,⟨⟨Z1019,Z4490,Z1019,Z1019⟩,⟨Z1833,Z5463,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,(R (R Z6916 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7318,Z88⟩,⟨(R u29 Z1266 29),(R Z4636 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5560 u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2774,Z6108,Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3958,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1452,Z5326,Z1452,Z1452⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨Z2942,Z6624,Z2942,Z2942⟩⟩,⟨⟨Z920,(R Z4392 u103 103),Z920,Z920⟩,⟨(R u80 Z1638 80),Z5410,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5724,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6817 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4520,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),(R Z5482 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z5825 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,Z6996,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R (R Z7397 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1336,Z4684,Z1336,Z1336⟩,⟨(R u106 Z2171 106),Z5582,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2802,(R (R Z6232 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u106 Z505 106),Z4296,(R (R Z7753 u64 64) u128 128),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),Z5346,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R Z5663 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2986 106),Z6696,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z953,(R Z4429 u100 100),Z953,Z953⟩,⟨(R u106 Z1755 106),Z5427,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2505 49),(R (R Z5753 u100 100) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6851,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1127,Z4547,Z1127,Z1127⟩,⟨Z1956,Z5504,Z1956,Z1956⟩,⟨Z2645,Z5856,Z2645,Z2645⟩,⟨Z3536,(R (R Z7026 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z7144 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1193,(R Z4583 u100 100),Z1193,Z1193⟩,⟨Z1998,Z5526,Z1998,Z1998⟩,⟨(R Z2679 u100 100),Z5980,(R Z2679 u100 100),(R Z2679 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1376,Z4710,Z1376,Z1376⟩,⟨Z2203,Z5606,Z2203,Z2203⟩,⟨Z2840,(R Z6512 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4345,(R (R Z7802 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5371,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R Z5686 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,Z6740,Z3026,Z3026⟩⟩,⟨⟨(R u24 Z990 24),Z4464,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1821,Z5450,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z5783 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),Z6888,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z7248,(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4614,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2042,(R (R Z5543 u100 100) u103 103),Z2042,Z2042⟩,⟨Z2751,(R Z6060 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R Z296 u72 72),Z3874,(R Z7691 u28 28),(R Z296 u72 72)⟩,⟨Z1408,Z4731,Z1408,Z1408⟩,⟨Z2229,(R Z5626 u103 103),Z2229,Z2229⟩,⟨(R Z2889 u88 88),Z6576,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4367,(R (R Z7848 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5391 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R (R Z5709 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3046,Z6774,Z3046,Z3046⟩⟩,⟨⟨Z1029,Z4499,Z1029,Z1029⟩,⟨Z1837,(R Z5468 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z5807,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,Z6954,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R Z7351 u28 28),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z4643 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z5564 u103 103),Z2083,Z2083⟩,⟨Z2778,Z6136,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z421 1),Z4256,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u1 Z421 1)⟩,⟨(R Z1462 u76 76),(R Z5330 u100 100),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2252 12),Z5648,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2957,Z6640,Z2957,Z2957⟩⟩,⟨⟨Z924,Z4404,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,(R Z5730 u103 103),Z2466,Z2466⟩,⟨Z3087,(R Z6832 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1077 93),Z4530,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z5486 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z5829 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z7003,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3765,(R (R Z7500 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1345,Z4690,Z1345,Z1345⟩,⟨(R u106 Z2177 106),Z5586,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2806,Z6276,Z2806,Z2806⟩⟩,⟨⟨(R u12 Z516 12),Z4312,(R (R Z7767 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u93 Z1489 93),Z5350,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),(R Z5668 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,(R (R Z6712 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z960,Z4434,Z960,Z960⟩,⟨Z1770,Z5431,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z5758 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6858,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1140,(R Z4555 u100 100),Z1140,Z1140⟩,⟨Z1963,Z5508,Z1963,Z1963⟩,⟨Z2650,Z5860,Z2650,Z2650⟩,⟨Z3566,Z7050,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R (R Z7157 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1197 u88 88),(R Z4588 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z5530,Z2003,Z2003⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3847,(R (R Z7596 u64 64) u128 128),(R Z244 u77 77)⟩,⟨(R Z1384 u28 28),Z4715,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2211,(R Z5612 u100 100),Z2211,Z2211⟩,⟨Z2846,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4351,(R (R Z7814 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5376 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5696,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3031,(R (R Z6747 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R u24 Z996 24),Z4470,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R Z5454 u100 100),Z1825,Z1825⟩,⟨(R u49 Z2530 49),(R Z5787 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3260 u128 128),Z6894,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,Z7259,(R u65 Z65 65)⟩,⟨(R u24 Z1216 24),Z4619,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u8 Z2046 8),(R Z5548 u100 100),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2763,Z6076,Z2763,Z2763⟩⟩,⟨⟨Z300,Z3879,(R Z7703 u28 28),Z300⟩,⟨Z1412,Z5316,Z1412,Z1412⟩,⟨Z2236,(R Z5630 u103 103),Z2236,Z2236⟩,⟨Z2893,Z6592,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4372,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5396 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),(R Z5714 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,Z6797,Z3050,Z3050⟩⟩,⟨⟨(R Z1036 u88 88),Z4506,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1844,(R Z5472 u100 100),Z1844,Z1844⟩,⟨(R u49 Z2577 49),Z5811,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3361,Z6964,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R (R Z7361 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1304,(R Z4648 u103 103),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5574,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2782,Z6160,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z4272,Z7735,(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),Z5336,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2262 12),Z5652,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2970 u42 42),Z6656,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z929,Z4410,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),Z5741,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3094,Z6839,Z3094,Z3094⟩⟩,⟨⟨Z1095,Z4535,Z1095,Z1095⟩,⟨Z1946,Z5496,Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R Z5833 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,Z7010,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3773,Z7525,(R u8 Z160 8)⟩,⟨Z1349,Z4695,Z1349,Z1349⟩,⟨(R u106 Z2182 106),Z5592,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2817,(R Z6408 u28 28),Z2817,Z2817⟩⟩,⟨⟨Z554,Z4320,Z7772,Z554⟩,⟨(R u93 Z1495 93),Z5354,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z5672 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6721,Z2999,Z2999⟩⟩,⟨⟨Z969,Z4446,Z969,Z969⟩,⟨Z1786,(R Z5435 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2513 113),(R (R Z5764 u100 100) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),Z6863,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4566 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z5512,Z1968,Z1968⟩,⟨Z2654,Z5864,Z2654,Z2654⟩,⟨Z3579,(R (R Z7094 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38381 ok38381)
