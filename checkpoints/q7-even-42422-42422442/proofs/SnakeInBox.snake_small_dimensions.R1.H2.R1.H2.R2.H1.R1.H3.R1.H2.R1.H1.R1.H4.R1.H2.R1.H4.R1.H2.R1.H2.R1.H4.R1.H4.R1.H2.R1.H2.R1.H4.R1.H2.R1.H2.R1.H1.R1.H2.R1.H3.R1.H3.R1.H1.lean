import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 7674593222366639472676) (lf 57349)) (node (lf 10920940896786378440740) (lf 136353670520916) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1044949476249731208) (lf 9297969756748374245422) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2105583) (lf 1107993268728021060) (lf 2105583) (lf 2105583))) (node (node (lf 22541129293831) (lf 116561319460880) (lf 140750642249784) (lf 22541129293831)) (node (lf 1466419) (lf 1144008871808172048) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1117002670965063734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 8560027915313891016712) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161207443) (lf 1008898686447255592) (lf 1108015258624950360) (lf 14161207443)) (node (lf 499763) (lf 7084324430306089467934) (lf 499763) (lf 499763)) (node (lf 15101305041) (lf 1130494775062216712) (lf 15101305041) (lf 15101305041)) (node (lf 17249018049) (lf 140746884055052) (lf 17249018049) (lf 17249018049))) (node (node (lf 1581215) (lf 136351521988660) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 7822320299542938452008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 57731139051561) (lf 1130494776001740822) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506477) (lf 9002749779680795328532) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597575) (lf 3252619) (lf 882795692824231972) (lf 1597575)) (node (lf 3154468875) (lf 1144031966183538774) (lf 3154468875) (lf 3154468875)) (node (lf 122059750981774) (lf 7896107279136445759534) (lf 122059750981774) (lf 122059750981774)) (node (lf 16443662547) (lf 17181925446) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 139646432993296) (lf 140753058463800) (lf 2885804043)) (node (lf 31339638579221) (lf 1008905279020367888) (lf 31339638579221) (lf 31339638579221)) (node (lf 778323) (lf 8265096213702441074752) (lf 778323) (lf 778323)) (node (lf 1153058410315284712) (lf 1107960283043250184) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30238650327059) (lf 900814494413422636) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 7379508364282998194206) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 698136016963354636) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 8707908114877520871436) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 136351656992822) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704851525) (lf 7084333445201925619756) (lf 5704851525) (lf 5704851525)) (node (lf 9150634525732254580904) (lf 90170356072484) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 1098959680724058132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 1098968476817227812) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 1144052852273938499) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309199059) (lf 1135043457217167406) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 17181139032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9463480452) (lf 864777994370547742) (lf 1062957271447437380) (lf 9463480452)) (node (lf 1098981675319574676) (lf 136352327270416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728667) (lf 9371900862525073948744) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 639588118806249484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 819750794189783086) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 7896107270340352737310) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1130533258238197772) (lf 7852564549) (lf 7852564549)) (node (lf 3293463) (lf 1153011674090078222) (lf 3293463) (lf 3293463))) (node (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 1116992774689177644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980484331) (lf 1130534359494672422) (lf 16980484331) (lf 16980484331)) (node (lf 3260743) (lf 1153011674626949142) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 95668450738192) (lf 1044926379994955814) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 819747494782369808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206597) (lf 8265096207105371308084) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 140754334695542) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745222795) (lf 1135014319085289502) (lf 17180590150) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 1135024762163740688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843423) (lf 9371954913417183887446) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 7674584201973245181964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 819754092724666420) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 1144050655398182942) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 738675560972320788) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 140747018387470) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707362447522) (lf 1008916280780783688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 138005084799032) (lf 1958119) (lf 1958119)) (node (lf 3277145) (lf 1044917583901933590) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 1153012775078117412) (lf 155655)) (node (lf 128104447402149) (lf 1144030862041055299) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 7896026214343152943150) (lf 15772246155) (lf 15772246155)) (node (lf 1941737) (lf 114359611818054) (lf 1941737) (lf 1941737))) (node (node (lf 79791760605864921497911300) (lf 117660831105040) (lf 129749620408376) (lf 79791760605864921497911300)) (node (lf 3691405331) (lf 900815587817930768) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553951382) (lf 8265105215404137693238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 1153012773199069192) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5704425491) (lf 1134999473396146216) (lf 1153056760107286632) (lf 5704425491)) (node (lf 516139) (lf 8264916051025648255006) (lf 516139) (lf 516139)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 175926223011896) (lf 9298059825442386935848) (lf 175926223011896) (lf 175926223011896)) (node (lf 13282128667113555558440) (lf 1130517865746268182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506479) (lf 747678907909849108) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1044925280483328036) (lf 1335443)) (node (lf 11611234443) (lf 1135030259721961539) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 7896161322331974303790) (lf 130856783528078) (lf 130856783528078)) (node (lf 2007157) (lf 1062963871671484496) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 774708756708950046) (lf 140753863868472) (lf 13624270987)) (node (lf 64325255864341) (lf 864791188308672528) (lf 64325255864341) (lf 64325255864341)) (node (lf 1558312547588390986) (lf 8265105220901695832128) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140754200477928) (lf 9076734907762302648328) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10256632915856606773254) (lf 1008900885470511148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 76974068793356) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 6051198666989325418510) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 1135007169977540662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1116988376642601004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 140754334023716) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 1098959680724205588) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 98966985793588) (lf 9076861023945032040484) (lf 11074084997)) (node (lf 11611185293) (lf 783713199668314128) (lf 11611185293) (lf 11611185293)) (node (lf 8929188018558074372242) (lf 8264961099116549947444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028021) (lf 1130533264412213352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11543879812) (lf 954849988058832926) (lf 140750642413636) (lf 11543879812)) (node (lf 1499191) (lf 963880277192015888) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 9298167929425630068808) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 666609714423037964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 954858789453594670) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 9371846796239801221150) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 140754333827084) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 747675609374965774) (lf 3440925) (lf 3440925))) (node (node (lf 56627600613383) (lf 1135012670153392192) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535120453701) (lf 7896071249239915102252) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 107762541953080) (lf 15906676909) (lf 15906676909)) (node (lf 3440973) (lf 8707610882799672016918) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764852231) (lf 98960543219728) (lf 1044926379995103270) (lf 4764852231)) (node (lf 16040452239) (lf 1134999473395925008) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364884) (lf 9298167918430513791028) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975162455) (lf 7674476113383164837896) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11745353871) (lf 774711505823563816) (lf 1108015258624950342) (lf 11745353871)) (node (lf 1107989974220161190) (lf 1144037459110920208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967038111) (lf 1135043460572610656) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002305) (lf 1153011673955860492) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 156134677839884) (lf 900818892459933748) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575607) (lf 8264916056523206393896) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 1130511268542185492) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 6051207677487115059220) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 1135017065582231619) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 1117015864433705004) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958063) (lf 107762541969476) (lf 1958063) (lf 1958063)) (node (lf 3391835) (lf 9076734915458884042774) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 90165859516452) (lf 1106053)) (node (lf 11342749833) (lf 136353804476502) (lf 11342749833) (lf 11342749833)) (node (lf 5436383245) (lf 7379562416274619760686) (lf 5436383245) (lf 5436383245)) (node (lf 17248886993) (lf 16845045830) (lf 17248886993) (lf 17248886993))) (node (node (lf 13490004103) (lf 123158389325840) (lf 114355115524152) (lf 13490004103)) (node (lf 12148170899) (lf 136351119163408) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 9371954895824997842998) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968232630) (lf 882780298453483528) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12147925139) (lf 1144021519011135528) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 6641611579735509680158) (lf 1564861) (lf 1564861)) (node (lf 942147) (lf 137997836812296) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 1044912086343794700) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 864791188510081078) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1117010366607048744) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 1130534358420930582) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 1044916484390191124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3416479) (lf 936838888352776228) (lf 872488965)) (node (lf 15771984011) (lf 1144037463741677664) (lf 15771984011) (lf 15771984011)) (node (lf 6510223377) (lf 9371900848231422787630) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 1130538760359821392) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 106507) (lf 783713201077731358) (lf 1098986069003124804) (lf 106507)) (node (lf 93091568025198314593337364) (lf 1008906378532012048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 1117015865775882304) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 140746615881736) (lf 2072827) (lf 2072827))) (node (node (lf 10256777044239291965446) (lf 136352529481772) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575925) (lf 1116992773749653534) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 137998105100300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 6124994650483552600078) (lf 3375377) (lf 3375377))) (node (node (lf 99517413499013) (lf 900825483422752832) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 7822230229749414133804) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 1130511269750145062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 738672806019235862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 16644333635) (lf 1044926379994841126) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 900806791724777488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 8265006135112823734324) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 1071986464089030764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 17043571204103) (lf 1008895937332641822) (lf 114355115524166) (lf 17043571204103)) (node (lf 65424767508519) (lf 1144024264971190288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 1117010369559838804) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 8559955859918876213260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551422750854) (lf 1008901980485607470) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1135012671898681516) (lf 9371900839435329765406) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676933) (lf 137998239203342) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1153012773601722382) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 1144019866924638272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 9371810775139363586092) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 10402594872) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 1098960780235571222) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 105557613084688) (lf 9003056034351061729318) (lf 9597689991)) (node (lf 12953444525) (lf 819749693805658128) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 9076428662987640897544) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 44531361898505) (lf 819747502097350696) (lf 1107999865461997648) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 7379454321087469649950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 129752774959212) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 8560036924712169029644) (lf 17249067233) (lf 17249067233))) (node (node (lf 1288081174635470870) (lf 954870335466537012) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292335) (lf 7084360464600666636328) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 1130531059751780372) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 9002686729286012026900) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174537) (lf 963886879429279828) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 1144050656337707052) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 107762542116932) (lf 140203773452463) (lf 140203773452463)) (node (lf 3318163) (lf 1098960780235833366) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1107975676205924388) (lf 1597573)) (node (lf 1044928033423917192) (lf 1135024762163740739) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495254454881517580) (lf 1116998272381616174) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1153052362330144976) (lf 138004682096710) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 900812293645844612) (lf 138546786885648) (lf 140751447654456) (lf 900812293645844612)) (node (lf 16308920467) (lf 864790088797028368) (lf 16308920467) (lf 16308920467)) (node (lf 12691792317210438565960) (lf 8265042170506912530496) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956300021) (lf 1153029265873731592) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295670933) (lf 810742495423397932) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1130533257969762312) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 1153035863212032012) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1135043456814514216) (lf 1614019) (lf 1614019)) (node (lf 16712016073) (lf 90170355810340) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 882786896731209748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 9076734923155465437220) (lf 1409392645)) (node (lf 59926403964941) (lf 139654621061246) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843409) (lf 9371909855430677545006) (lf 1843409) (lf 1843409)) (node (lf 139104933028083) (lf 129752774836312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020038157) (lf 819744752982736926) (lf 8560226106682844512324) (lf 3020038157)) (node (lf 103915996881045) (lf 900825483422728208) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 1144050657679884352) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 6051171644292049518604) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1144008871808360492) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 137998105247756) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 738668408912248846) (lf 3195157) (lf 3195157))) (node (node (lf 8412490009117514285188) (lf 963875884313002048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 9371756731943835041836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501029) (lf 1044926383417786406) (lf 8389501029) (lf 8389501029)) (node (lf 3342661) (lf 738672808166719510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 92369915805712) (lf 882796792335859750) (lf 7231862348606289805445)) (node (lf 61026049810447) (lf 136350045290512) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544182333624451366932) (lf 8265042163909842763828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9298276040563618513108) (lf 140754334613612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25840603750407) (lf 136350045593630) (lf 140751447654470) (lf 25840603750407)) (node (lf 65424633159703) (lf 1135023662652096528) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 1135043459767304276) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106334) (lf 7674521151578461880332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1220745) (lf 1135002771931029550) (lf 1220745) (lf 1220745)) (node (lf 4362592287) (lf 1117015863494180894) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1062934733740933134) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 1044913185855307790) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 954873085252239432) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 8265096202707324796972) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 129752774836280) (lf 17114718443) (lf 17114718443)) (node (lf 3424599) (lf 882787996242837526) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 109955995164688) (lf 936856480001851448) (lf 11208351879)) (node (lf 1417385) (lf 963864884028997648) (lf 1417385) (lf 1417385)) (node (lf 65426915254295) (lf 1116998272918487094) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672215) (lf 1152999579059339272) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1225023080250851336) (lf 954855490918711336) (lf 1153051260938453072) (lf 1225023080250851336)) (node (lf 35737953542185) (lf 9371702681051725103134) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556818512) (lf 1130484879457419272) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224751809) (lf 936825693676175372) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 14966579351) (lf 1008905283517022260) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 1116991674909098024) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1130537656821645332) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 738671707447132180) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999397) (lf 1008922871206674499) (lf 57728185999397) (lf 57728185999397)) (node (lf 127557309112516) (lf 7822230230848925761582) (lf 127557309112516) (lf 127557309112516)) (node (lf 1958125) (lf 1062957274601717828) (lf 1958125) (lf 1958125)) (node (lf 3490145) (lf 9076861016248450646038) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3260771) (lf 747687704002871332) (lf 90117)) (node (lf 10920940896786378424328) (lf 1135023665269669972) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 614411) (lf 9371756733043346669614) (lf 614411) (lf 614411)) (node (lf 1958097) (lf 1130538759554515012) (lf 1958097) (lf 1958097))) (node (node (lf 40133315338245) (lf 117653515821072) (lf 114354578571320) (lf 40133315338245)) (node (lf 3691421747) (lf 810743593928343568) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 8265096208204882935862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421719) (lf 1153011673687425032) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 140753461166168) (lf 7748434236364146507923)) (node (lf 499755) (lf 7379472335485979164702) (lf 499755) (lf 499755)) (node (lf 17248821469) (lf 85221278416904) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171569856) (lf 882782497476739084) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1843359) (lf 136352529547316) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 7896107275837910876200) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621353597059760200) (lf 85222217941014) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359023) (lf 1153011674492731412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3277175) (lf 1153029267752779812) (lf 1204363)) (node (lf 7181033515) (lf 136354475016259) (lf 7181033515) (lf 7181033515)) (node (lf 130855844003982) (lf 8265042160611307880494) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577880275) (lf 114359611883600) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 139651063988240) (lf 1108015258624950328) (lf 9597722763)) (node (lf 64324987412501) (lf 136351521865744) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 1117009268706017344) (lf 778315) (lf 778315)) (node (lf 1153058410315284712) (lf 140746615734280) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 47830836371475) (lf 900814488306475052) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 7822230222052832739358) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1130481581190922252) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 1153049057351761932) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 136351656206390) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899512325) (lf 7822203208151649861676) (lf 4899512325) (lf 4899512325)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 140747421040660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 1107975676206186532) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 1144052856904466556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 1144050656471924782) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 17180876888) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 94567463469188) (lf 900806791725080606) (lf 1071964470836396100) (lf 94567463469188)) (node (lf 1098977826827436180) (lf 1135012667535654928) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 8265105225299742343240) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 8559928838321111941132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 864786796906020910) (lf 14429642887) (lf 14429642887)) (node (lf 1024061) (lf 8265042151815214858270) (lf 1024061) (lf 1024061)) (node (lf 7852564517) (lf 1130537656284774412) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 747675607227482126) (lf 3326231) (lf 3326231))) (node (node (lf 25841275035655) (lf 136352328081472) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217821732469624815622) (lf 9371765739143089799212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 1130537658029604902) (lf 15906726061) (lf 15906726061)) (node (lf 3293511) (lf 747680005273993238) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 107214061027344) (lf 140748629000230) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 900812289282998288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704470204565) (lf 1117009267900710964) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 6124949611188743929864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938911367) (lf 1144003926154002462) (lf 1099005860212703302) (lf 96217938911367)) (node (lf 135802505322663) (lf 1144031961552699408) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114603743) (lf 1135043459901522006) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002361) (lf 738667310608580620) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 19059081228) (lf 864790088797028387) (lf 19059081228) (lf 19059081228)) (node (lf 4228243487) (lf 9372080983420424912926) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 936826793724870670) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 136352864952392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 1117010366875484204) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 138005219033144) (lf 16040911023) (lf 16040911023)) (node (lf 3293529) (lf 1062931982679851030) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 882795691481956388) (lf 548871)) (node (lf 11342766217) (lf 1144030866671910996) (lf 11342766217) (lf 11342766217)) (node (lf 7315529803) (lf 8264961095818015064110) (lf 7315529803) (lf 7315529803)) (node (lf 17248919761) (lf 138002668585030) (lf 17248919761) (lf 17248919761))) (node (node (lf 9740205152082650513412) (lf 123151745048592) (lf 134148203790392) (lf 9740205152082650513412)) (node (lf 7717969971) (lf 954858784151683088) (lf 7717969971) (lf 7717969971)) (node (lf 135254360342678) (lf 9371909859828724056118) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310192311) (lf 936823494652919816) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3556941829) (lf 1135014319756378152) (lf 9076870070726705397868) (lf 3556941829)) (node (lf 1007679) (lf 1116987276191432734) (lf 1007679) (lf 1007679)) (node (lf 827459) (lf 137997836664840) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 1153029266142167052) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 7896161319033439420456) (lf 1581247) (lf 1581247)) (node (lf 1621353597059530792) (lf 1044920335768289302) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3277107) (lf 8560036929110215540756) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1062939679261245476) (lf 1597587)) (node (lf 15772000427) (lf 1135030264486920288) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 8265096203806836424750) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 1130533262801600592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 774706001822973982) (lf 936856480001867844) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 900819985864507408) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1117010368217661504) (lf 1827037) (lf 1827037)) (node (lf 140754200461544) (lf 1153035862943596552) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10256777031044682629126) (lf 1008900880973979692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 9371756724247253647390) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 137998104985612) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 6124985643284297842702) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044026257412) (lf 1135014320695902262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 9297942734051098345516) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 91269867438118) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 9003056024455457079316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 105564055560256) (lf 1153051257985663012) (lf 13221568645)) (node (lf 15906218149) (lf 810734797835190288) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 7379562419573154644020) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1130537662458789992) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1171471) (lf 954870333990141982) (lf 8707908145663846449220) (lf 1171471)) (node (lf 31339772796967) (lf 1008916274136809488) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 9371954905720602493000) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 7231790286609372577804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615985488007) (lf 963865988708352046) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 8265096195010743402526) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130484879860072462) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 8560036925811680657422) (lf 3473693) (lf 3473693))) (node (node (lf 30239724199943) (lf 1135012667535679552) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 8265006130714777223212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484269) (lf 138001863180344) (lf 16980484269) (lf 16980484269)) (node (lf 3457357) (lf 82468070162454) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 100066497314832) (lf 1062940778773020710) (lf 2617434119)) (node (lf 131403384938639) (lf 1144006672784883728) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 9371954894725486215220) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975031351) (lf 630578720528236552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 878296496611885096) (lf 1044949469739286608) (lf 783713206178758790)) (node (lf 1107989974220161174) (lf 138555109113872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2089183) (lf 1144050659827368032) (lf 2089183) (lf 2089183)) (node (lf 17249067257) (lf 747674507715854348) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302559) (lf 900818886352986164) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1116987276862521384) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 1130517865612050452) (lf 7986798663) (lf 7986798663)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174565) (lf 1135017070347386952) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 9298167914032467279916) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718443) (lf 138001863196740) (lf 17114718443) (lf 17114718443)) (node (lf 3473755) (lf 1153035863883120662) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1044925280483213348) (lf 1138821)) (node (lf 15637749925) (lf 136353803845699) (lf 15637749925) (lf 15637749925)) (node (lf 7315529741) (lf 7822284274044454305838) (lf 7315529741) (lf 7315529741)) (node (lf 2105577) (lf 138004279394374) (lf 2105577) (lf 2105577))) (node (node (lf 11342520453) (lf 16644333584) (lf 1044949469739221048) (lf 11342520453)) (node (lf 16308936883) (lf 1135002771930857488) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 9372080996614564446262) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150697582724241866934) (lf 7674728314962298044424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 783720904101576748) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 7379481342685233922078) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 140746884169740) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 900819991971561526) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1117015864165269544) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 1130537656955863062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178809) (lf 1098959680723943444) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 8560226089090658467876) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 138555109433468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750363153) (lf 8265105211006091182126) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 140754334384208) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140957189) (lf 810737553727979550) (lf 1107993268392083524) (lf 1140957189)) (node (lf 93091568025196665124454420) (lf 136351656099856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810587) (lf 9298167925027583557696) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 1153049057083326472) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279781031942) (lf 1135001675037114412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 7379562407478526738462) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 936833944040112140) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 6125057700878335901710) (lf 3408145) (lf 3408145))) (node (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 8264952087519248678956) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 137999849930790) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 7231862349700968775702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 89620801110032) (lf 1098969576328593446) (lf 11074183301)) (node (lf 1433647) (lf 954849988058529808) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 1116998272784269364) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 1099008061853302892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25839664226311) (lf 1008893184392585246) (lf 1044949469739221062) (lf 25839664226311)) (node (lf 65424767508503) (lf 963886874261880848) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338135) (lf 1117015867118059604) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 9002677717688710758412) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237141) (lf 1008913530592428078) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 1117010365935960094) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130511268139532302) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 882783596854050830) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952352403462) (lf 1144021520621748288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7822320301741961707564) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438324271) (lf 16845045816) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539285) (lf 1107967979624529942) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 107215269134352) (lf 1153049059096592422) (lf 10134560903)) (node (lf 1433773) (lf 864785690750451728) (lf 1433773) (lf 1433773)) (node (lf 48934106587159) (lf 7379562420672666271798) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538391) (lf 6124958618387998687240) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 140751447720016) (lf 44531361882121)) (node (lf 35737953558581) (lf 8264898036627138740254) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457315920) (lf 698134917183275016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067201) (lf 8707610877302113878028) (lf 17249067201) (lf 17249067201))) (node (node (lf 1288081174635470862) (lf 963869287243235380) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292319) (lf 7379508369780556333096) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 1062934734143586324) (lf 16577798375) (lf 16577798375)) (node (lf 3506473) (lf 6125057704176870785044) (lf 3506473) (lf 3506473))) (node (node (lf 57728185999399) (lf 963886874261880899) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 138001863344196) (lf 17114718383) (lf 17114718383)) (node (lf 3375457) (lf 140747555405846) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 140748494667812) (lf 1138823)) (node (lf 3154485291) (lf 1135024766928781398) (lf 3154485291) (lf 3154485291)) (node (lf 1495254455284170764) (lf 9298023799943902789678) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 7986913395) (lf 138005219033158) (lf 7986913395) (lf 7986913395))) (node (node (lf 1138699) (lf 138549404860432) (lf 127550328864824) (lf 1138699)) (node (lf 8929043885775664726162) (lf 900818886352863248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549287205854937160) (lf 1117002671636152384) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905775554793) (lf 936823494653034504) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283269) (lf 819749701120606252) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 1116988375703076894) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1130537656016338952) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 1044912086343942156) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1144050656069271592) (lf 1663171) (lf 1663171)) (node (lf 16712016041) (lf 882795697320525860) (lf 16712016041) (lf 16712016041)) (node (lf 3391803) (lf 1153029266679037972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 1153035864822644772) (lf 2483134469)) (node (lf 59926403915789) (lf 139654620758083) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 1117015864567922734) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320661) (lf 138004547862616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 106501) (lf 819741998096760862) (lf 9002947964452679057476) (lf 106501)) (node (lf 134702322458773) (lf 954868679756480528) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 9372081002112122585152) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 6124958620587021942796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671546503) (lf 1144021519279570988) (lf 10671546503) (lf 10671546503)) (node (lf 499765) (lf 1116998271307874334) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 1044920335097200652) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 7674584203072756809742) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 963875879145463872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 7084369473998944649260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792429613) (lf 1130531060959739942) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 8560027923010472411158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 94568939094032) (lf 1153029267886997542) (lf 1105927)) (node (lf 61026049777679) (lf 1134993975837704208) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308436063486623764) (lf 1117002670830846004) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9298276040563618513076) (lf 1130537662861443182) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961448974183116652550) (lf 136352529367070) (lf 127550328864838) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 1144030862041055248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054815) (lf 1144050659022061652) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106302) (lf 6125057699778824273932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10067542152) (lf 1144009973803499566) (lf 10067542152) (lf 10067542152)) (node (lf 8523358271) (lf 9298167906335885885470) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 140747891392526) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 1062927584633225230) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 963880277192015939) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1117009267363840044) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958123) (lf 138004547862584) (lf 1958123) (lf 1958123)) (node (lf 3539287) (lf 1153029266813255702) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 109964249595920) (lf 107758045659192) (lf 11208417415)) (node (lf 1581229) (lf 1008900880973791248) (lf 1581229) (lf 1581229)) (node (lf 65426780905495) (lf 9298023804341949300790) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 6125057697579801018376) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1225023080250834952) (lf 954870334661230632) (lf 1062977062656868440) (lf 1225023080250834952)) (node (lf 1405158271937331252) (lf 6420241643651337650206) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 193520556769360) (lf 1130485978969063432) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249050849) (lf 76971719983116) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819095695) (lf 1008905279020490804) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 7379517376979811090472) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 1130538756333289492) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7674584206371291693076) (lf 3326251) (lf 3326251))) (node (node (lf 57727112224777) (lf 1008922877850550356) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362699776136) (lf 7896017207143898185774) (lf 114362699776136) (lf 114362699776136)) (node (lf 17248936169) (lf 1130533261996294212) (lf 17248936169) (lf 17248936169)) (node (lf 3514795) (lf 747687701855387684) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 8560036937906308562980) (lf 155653)) (node (lf 11342766245) (lf 1135023662652096579) (lf 11342766245) (lf 11342766245)) (node (lf 1925323) (lf 7084369475098456277038) (lf 1925323) (lf 1925323)) (node (lf 17248919785) (lf 140750642962500) (lf 17248919785) (lf 17248919785))) (node (node (lf 40134926016521) (lf 117658683621392) (lf 5906153528) (lf 40134926016521)) (node (lf 3557187603) (lf 819750793317302288) (lf 3557187603) (lf 3557187603)) (node (lf 135254830145746) (lf 1117009268034928694) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421687) (lf 747672308692598792) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 136350717468712) (lf 140753863868504) (lf 1220629)) (node (lf 1007677) (lf 7822194193255813709854) (lf 1007677) (lf 1007677)) (node (lf 17248821457) (lf 137997836550152) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))) (node (node (lf 1843393) (lf 1135006073083625524) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 8265042157312772997160) (lf 175926223028284) (lf 175926223028284)) (node (lf 1621353597059760168) (lf 137998776074262) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3408175) (lf 747678905762365460) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3309943) (lf 936838887815823396) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 136354475827296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978771065159822) (lf 1117002670428192814) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880243) (lf 138002668650576) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 756691603313459230) (lf 140753326932024) (lf 13624254603)) (node (lf 31339638464533) (lf 1135006070465789968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007711) (lf 9298113881832055013440) (lf 1007711) (lf 1007711)) (node (lf 140754200477940) (lf 936823495189987336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 47830836371463) (lf 954857689941966892) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1130484879725854732) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 9076861010750892507148) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338053) (lf 136352529563702) (lf 29140078338053) (lf 29140078338053)) (node (lf 6778691653) (lf 7895990184446622285868) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 1062939682415673380) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 936830092259754004) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 94568939282476) (lf 140748494929956) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 756691601501437968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309215443) (lf 9372080992216517935150) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 17181925464) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11543879818) (lf 900827138461597726) (lf 1098986069003272260) (lf 11543879818)) (node (lf 9002857884217955877012) (lf 1144019866924613648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1117010368754532424) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131196) (lf 1152999579327774732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429905047) (lf 900815587817930787) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 1117002669354450974) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 140747891376140) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 7231871352502177021966) (lf 3375389) (lf 3375389))) (node (node (lf 56628003282983) (lf 136352327295040) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 7379562415175108132908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 1130538757541249062) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 747680007421476886) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 98959536447504) (lf 936839987864404006) (lf 1543626759)) (node (lf 11745419407) (lf 1008898681950502928) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364932) (lf 8265105214304626065460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 630578718380752904) (lf 2023543) (lf 2023543))) (node (node (lf 10671480967) (lf 1144001175226966046) (lf 1108013059601662022) (lf 10671480967)) (node (lf 135801968320663) (lf 136354475016208) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 1144050659156279382) (lf 1827031) (lf 1827031)) (node (lf 17249067261) (lf 8560027917512914272268) (lf 17249067261) (lf 17249067261))) (node (node (lf 19059408916) (lf 864790095440904244) (lf 19059408916) (lf 19059408916)) (node (lf 8523341871) (lf 6715389554328785485864) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 85222083723284) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1153049057485979662) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 136352864206915) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 9298122878036193493036) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089199) (lf 17181139000) (lf 2089199) (lf 2089199)) (node (lf 3342681) (lf 140747555258390) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3260777) (lf 90164651556900) (lf 548883)) (node (lf 15637749927) (lf 1008923970718318659) (lf 15637749927) (lf 15637749927)) (node (lf 7315480589) (lf 1116992774823395374) (lf 7315480589) (lf 7315480589)) (node (lf 2105581) (lf 10402594886) (lf 2105581) (lf 2105581))) (node (node (lf 9740205152083120300038) (lf 123156241842192) (lf 135247849635896) (lf 9740205152083120300038)) (node (lf 92487031301390908245950482) (lf 963865983540641808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254830145686) (lf 1117015865104793654) (lf 135254830145686) (lf 135254830145686)) (node (lf 9372063017957968363734) (lf 1044909887320424456) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5704687637) (lf 1144006675268616232) (lf 9076897092324469669996) (lf 5704687637)) (node (lf 417835) (lf 9297933719155262193694) (lf 417835) (lf 417835)) (node (lf 942183) (lf 936833943771676680) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 936825693676290060) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 1144013269854871604) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 1117009267095404584) (lf 1581245) (lf 1581245)) (node (lf 1621353596925313064) (lf 1130531059885998102) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3424565) (lf 81368558534676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 1098968476817080356) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1144037461594194016) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 1117009267498057774) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 1130534362313244752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1155085) (lf 878296495940796446) (lf 107758045675588) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 954863182198259728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 9298122889031309770816) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 1044909887320686600) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044239291965458) (lf 1008913530458210348) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9224227824150015983770) (lf 7379517371482252951582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 882790748511567884) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 666610813934665742) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 9371729710346070769708) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 91267719954470) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 9076861015148939018260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 116559171977283) (lf 91264163184678) (lf 10000375941)) (node (lf 15906218125) (lf 819741997224149008) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158293) (lf 7822284277342989189172) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 1130538761970434152) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 17043571204107) (lf 963857187447791646) (lf 1153049061109858372) (lf 17043571204107)) (node (lf 31339772796951) (lf 136352864206864) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353237) (lf 1135043458961997896) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902529086) (lf 7674512144379207122956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171532423) (lf 1008901980485435427) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 1117009266424315934) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1130485979371716622) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 8707610878401625505806) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 1135014321366990912) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 1116998272247398444) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 10402447416) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375445) (lf 82469278122006) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764917767) (lf 100060054863888) (lf 140748629147686) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 783720896249823248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1135043457619820596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390070) (lf 8559919828922833928200) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 1062963868517204048) (lf 9346855575561)) (node (lf 1107986125593821334) (lf 139654620758032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826975) (lf 9372081019704308629600) (lf 1826975) (lf 1826975)) (node (lf 141304358969569) (lf 7231871351402665394188) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1288063580368977934) (lf 954862087988478004) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575583) (lf 9371720700947792756776) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 137998642118676) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 675621311724306452) (lf 3309863) (lf 3309863))) (node (node (lf 22542605918217) (lf 1144024264971190339) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 936856485035114564) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490139) (lf 1044917583902081046) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1062939679261130788) (lf 1204357)) (node (lf 128104447385737) (lf 136353804738646) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315431437) (lf 7896071250339426730030) (lf 7315431437) (lf 7315431437)) (node (lf 1908945) (lf 129752774836294) (lf 1908945) (lf 1908945))) (node (node (lf 13490004101) (lf 16643547152) (lf 1062963868517138488) (lf 13490004101)) (node (lf 12282388627) (lf 1144009971319816208) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 7822320312737077985344) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957162926262) (lf 882780299661443080) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12147925125) (lf 878297596391964716) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 7822203200455068467230) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 1130531058946473992) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 936825694213242892) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9298167911833444024360) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 140754333909014) (lf 16712016101) (lf 16712016101)) (node (lf 3211577) (lf 140747420925972) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 8707800041680603316260) (lf 2483101701)) (node (lf 1417261) (lf 138555109113923) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 1117010367009701934) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781798452) (lf 127553751547992) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3020038157) (lf 810734798842003486) (lf 140750642266180) (lf 3020038157)) (node (lf 99517816152213) (lf 1135007169977434128) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 9371954901322555981888) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 9076861008551869251592) (lf 2056435) (lf 2056435))) (node (node (lf 10671546515) (lf 1135001672419401772) (lf 10671546515) (lf 10671546515)) (node (lf 532541) (lf 7822284265248361283614) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 1130517865075179532) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 738668407972724750) (lf 3457297) (lf 3457297))) (node (node (lf 6641602578041397330052) (lf 954868685058244672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954873085387358340) (lf 1116991675177533484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389501035) (lf 1130517866820010022) (lf 8389501035) (lf 8389501035)) (node (lf 3195205) (lf 738672806958759958) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 86865915133968) (lf 140748628885542) (lf 13221666949)) (node (lf 25841409253391) (lf 963857187447488528) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 9298023803242437673012) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 1130537662727225452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 1098992666072973382) (lf 25840603766799)) (node (lf 30239992635415) (lf 1008922871206674448) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523620447) (lf 9298167936022699835476) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 1153002877862707212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10134659209) (lf 136351120121902) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 9298122870339612098590) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 137998239318030) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 936826793187803150) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 954873083104755784) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 8265042159511796252716) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 127553751547960) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359063) (lf 140747555143702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 109955994902544) (lf 9076861025044543668262) (lf 11208302727)) (node (lf 1433769) (lf 900814488306286608) (lf 1433769) (lf 1433769)) (node (lf 65426915254343) (lf 7822284278442500816950) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538359) (lf 639585917635510280) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1224988445433233416) (lf 900812295390167080) (lf 8707908152260916215888) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 1116985077168144414) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457315920) (lf 1130480481410842632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249050873) (lf 1153012773467504652) (lf 17249050873) (lf 17249050873))) (node (node (lf 10671546511) (lf 963869282075697204) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 7822230227550390878248) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 1130533258775068692) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 738671706507608084) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241161) (lf 963886881576763476) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960233) (lf 1044942876092203076) (lf 16040960233) (lf 16040960233)) (node (lf 3408225) (lf 9003056025554968707094) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 882795691616272420) (lf 1204359)) (node (lf 3020251147) (lf 1144031964036055126) (lf 3020251147) (lf 3020251147)) (node (lf 16040730767) (lf 9371810776238875213870) (lf 16040730767) (lf 16040730767)) (node (lf 7986896947) (lf 17181139014) (lf 7986896947) (lf 7986896947))) (node (node (lf 1006739467) (lf 138546787147792) (lf 135247849783352) (lf 1006739467)) (node (lf 1482805) (lf 954862082686615568) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977352) (lf 9298059838636526469184) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141303956300009) (lf 74772696842248) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087049461892) (lf 864785697394393132) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 9297942726354516951070) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1130538755527983112) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1062926485121859596) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 1008906378532118582) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 6641611587432091074604) (lf 1728707) (lf 1728707)) (node (lf 15638012073) (lf 90170355925028) (lf 15638012073) (lf 15638012073)) (node (lf 3473723) (lf 81369766608916) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1044925280483475492) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 139654621323390) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839167571) (lf 9298167915131978907694) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 134148673929304) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 368653) (lf 878301993499017246) (lf 1153035866970128452) (lf 368653)) (node (lf 846776247694688404) (lf 963875879145439248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728715) (lf 8265096218100487585864) (lf 1728715) (lf 1728715)) (node (lf 1711436586065756220) (lf 639588116658765836) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12282224791) (lf 810743594935025710) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 9298023791147809767454) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 1130531059214909452) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 738668410120208398) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 7822239236948668891180) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693613) (lf 1062940781927301158) (lf 7315693613) (lf 7315693613)) (node (lf 3211591) (lf 8707601875600417259542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 94562496643088) (lf 936839987327451174) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 1144001175226662928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308434414017740820) (lf 9298059832039456702516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298276040563618382004) (lf 1130538762373087342) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 134148203937862) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 1008923970718318608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 1117015867252277334) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 738667308461096972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302683) (lf 1144009971319988270) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 9371954882630858309662) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 140754333843470) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 140747018272782) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 963880284506996808) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 9298113870836938735660) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 130852286480440) (lf 16040943791) (lf 16040943791)) (node (lf 3178841) (lf 936831191234428950) (lf 3178841) (lf 3178841)))) (node (node (node (lf 747680011046158471) (lf 116559171977232) (lf 1044942872669356088) (lf 747680011046158471)) (node (lf 1581225) (lf 136350984929296) (lf 1581225) (lf 1581225)) (node (lf 103367511432038939215151174) (lf 9371810780636921724982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775440087) (lf 738665109437841416) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1543675923) (lf 963862685005709347) (lf 1108013059601662040) (lf 1543675923)) (node (lf 1405154423445291048) (lf 6641602572536254922782) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 17249050817) (lf 1044912086343680012) (lf 17249050817) (lf 17249050817))) (node (node (lf 14966841503) (lf 1008913530995081268) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 8264961092519480180776) (lf 1581121) (lf 1581121)) (node (lf 1108016365787996326) (lf 140754333892628) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3375405) (lf 738671708655091732) (lf 3375405) (lf 3375405))) (node (node (lf 57728185999369) (lf 136353670258772) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556839309448) (lf 8264952088618760306734) (lf 127556839309448) (lf 127556839309448)) (node (lf 1958121) (lf 1130534361507938372) (lf 1958121) (lf 1958121)) (node (lf 3539297) (lf 7231871364596804927524) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 8707610890496253411364) (lf 548869)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 7379517380278345973806) (lf 1663115) (lf 1663115)) (node (lf 15906709713) (lf 140754334285892) (lf 15906709713) (lf 15906709713))) (node (node (lf 9740205138888510980100) (lf 117653516083216) (lf 127550328717368) (lf 9740205138888510980100)) (node (lf 7717953587) (lf 864786790262095888) (lf 7717953587) (lf 7717953587)) (node (lf 122060220809366) (lf 9371900852629469298742) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204310323415) (lf 8560036922513145774088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3556941843) (lf 1134999476013858856) (lf 9076861061328427384936) (lf 3556941843)) (node (lf 516147) (lf 7895981169550786134046) (lf 516147) (lf 516147)) (node (lf 1153045214564942032) (lf 882790748243132424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195139) (lf 882782498684698636) (lf 3195139) (lf 3195139))) (node (node (lf 15033958558) (lf 1135006070465912884) (lf 15033958558) (lf 15033958558)) (node (lf 175926223028280) (lf 1117002670025539624) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282128667113555558440) (lf 1130511268676403222) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457327) (lf 747678906701889556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3449251) (lf 90165859631140) (lf 1597579)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 130856783577230) (lf 9371846805035894243374) (lf 130856783577230) (lf 130856783577230)) (node (lf 9224480056519836713138) (lf 1130531063778312272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 878294296917508126) (lf 140753461166136) (lf 11476787339)) (node (lf 64325255864357) (lf 1144013269854748688) (lf 64325255864357) (lf 64325255864357)) (node (lf 680011) (lf 9371900858127027437632) (lf 680011) (lf 680011)) (node (lf 136905708437736) (lf 8560226073697495678984) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 47832447049751) (lf 954857684640227372) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 1116991674238009374) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1153051256375050252) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 1135007172595253302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5704818693) (lf 8264925065921484406828) (lf 5704818693) (lf 5704818693)) (node (lf 7449960491) (lf 140748495478820) (lf 7449960491) (lf 7449960491)) (node (lf 3408193) (lf 1044916484390453268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 95668450910254) (lf 1153049058962374692) (lf 10000343173)) (node (lf 11611234469) (lf 774706000279355408) (lf 11611234469) (lf 11611234469)) (node (lf 14430134419) (lf 7084369478396991160372) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028053) (lf 1062977065811017832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 94567463469188) (lf 954852741804097566) (lf 1107993268392230980) (lf 94567463469188)) (node (lf 1098981675319459988) (lf 954873077803057168) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 1117015866312753224) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345000124) (lf 6051198665889813790732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488019) (lf 954858784151683107) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 9298059819944828796958) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140746884603916) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 7674593210272011567118) (lf 3391773) (lf 3391773))) (node (node (lf 30239321546759) (lf 136352529645632) (lf 30239321546759) (lf 30239321546759)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 140754334040102) (lf 16980484325) (lf 16980484325)) (node (lf 3391821) (lf 8560036930209727168534) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 98966985670672) (lf 8560226090190170095654) (lf 2617368583)) (node (lf 16040452263) (lf 136350716461072) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1117015864970575924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 630578719320277000) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745222791) (lf 1144021518340046878) (lf 140753058463814) (lf 11745222791)) (node (lf 855784546461073558) (lf 1135030259721961488) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587351) (lf 9372081014206750490710) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002337) (lf 8707601870102859120652) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 19059408908) (lf 864790088998453300) (lf 19059408908) (lf 19059408908)) (node (lf 8523341855) (lf 7379472340983537303592) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 137998641856532) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 9076861011850404134926) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 136352865214536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9371909854331165917228) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718383) (lf 17181925432) (lf 17114718383) (lf 17114718383)) (node (lf 3359067) (lf 936831191771381782) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 936838887815708708) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1008923977362178134) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315529797) (lf 9371765740242601426990) (lf 7315529797) (lf 7315529797)) (node (lf 1941713) (lf 8255111238) (lf 1941713) (lf 1941713))) (node (node (lf 9740205152083120300036) (lf 123151745310736) (lf 17180442680) (lf 9740205152083120300036)) (node (lf 12282405043) (lf 1008901980485435408) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 9298167919530025418806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363702) (lf 140746615619592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10182981059645083369476) (lf 1144006672785104936) (lf 1153056760375722092) (lf 10182981059645083369476)) (node (lf 11585104751533025017898) (lf 9371720695450234617886) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843843) (lf 1130517864806744072) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 76971720097804) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 2105537) (lf 8265105207707556298792) (lf 2105537) (lf 2105537)) (node (lf 16712016103) (lf 1062934734277804054) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 81369766494228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3391869) (lf 140748494782500) (lf 1089541)) (node (lf 15772016811) (lf 1144037459110920259) (lf 15772016811) (lf 15772016811)) (node (lf 5436416017) (lf 9298113871936450363438) (lf 5436416017) (lf 5436416017)) (node (lf 68727329300533) (lf 1130537660848177232) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1140957195) (lf 783715955963707422) (lf 1044942872669372484) (lf 1140957195)) (node (lf 93091568025198314593337380) (lf 963870381587218448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 9371909865326282195008) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 1107960283043397640) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238822162438) (lf 136350985904172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 8264961087021922041886) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1130511268005314572) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 6051207674188580175886) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 1144014369366499382) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907571875973) (lf 7084360466799689891884) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 137999849816102) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 6125057705276382412822) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 117658683621443) (lf 91265371144230) (lf 11074117765)) (node (lf 130303739076749) (lf 864777994168942608) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 7896071253637961613364) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 140754334580840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25839664226315) (lf 963877533244899358) (lf 9076861041537218084932) (lf 25839664226315)) (node (lf 31339772698647) (lf 1135017065582231568) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295956) (lf 9372081006510169096264) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544902398014) (lf 666609716570521612) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782210711) (lf 1008901984982138926) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 9298113863140357341214) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 1130494775464869902) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 9076545759876487626766) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 1144019869408149568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9298023798844391161900) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598572) (lf 16844898360) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391829) (lf 1044917583901818902) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 105564055535632) (lf 8781695105466144456742) (lf 4765048839)) (node (lf 11745468585) (lf 810742494416699408) (lf 11745468585) (lf 11745468585)) (node (lf 1098999269653250196) (lf 1144050656874577972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798700558169410289718) (lf 8707493781512778776584) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44531361898509) (lf 810740302842593320) (lf 1098992666073038928) (lf 44531361898509)) (node (lf 1107989974220062870) (lf 1144052852273938448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114587295) (lf 1144052860461236348) (lf 17114587295) (lf 17114587295)) (node (lf 141304358969537) (lf 7674593209172499939340) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1288081172555022350) (lf 954862082686738484) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114341567) (lf 8264925063722461151272) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 1044920335634071572) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 675621313871790100) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 1135043457082949676) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 1130517868833275972) (lf 17114718439) (lf 17114718439)) (node (lf 3539291) (lf 1062931982679998486) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1098968476816965668) (lf 1335429)) (node (lf 15637749897) (lf 1135024764781297750) (lf 15637749897) (lf 15637749897)) (node (lf 1495239061718728716) (lf 8265006131814288850990) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2105553) (lf 138004547862598) (lf 2105553) (lf 2105553))) (node (node (lf 13490266249) (lf 16644595728) (lf 1098992666072973368) (lf 13490266249)) (node (lf 16308953267) (lf 819754091852234768) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332425) (lf 7896107289032050409536) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 8560172030501967134728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14295408773) (lf 810742501865848876) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 7895990176750040891422) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1062934733338279944) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8560226075896518934540) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 954863182198366262) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 9371954888128416448552) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 747687708499165220) (lf 15638241481) (lf 15638241481)) (node (lf 3277113) (lf 7674728321559367811092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 9002947946860493013028) (lf 4630585349)) (node (lf 24741897609229) (lf 138555109695612) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712329) (lf 9298122879135705120814) (lf 1712329) (lf 1712329)) (node (lf 13724904574675183108148) (lf 138004279394392) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 139277) (lf 878300893987373086) (lf 936856480538820676) (lf 139277)) (node (lf 134702322573477) (lf 1144014369366392848) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1135043458425126976) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 5460875833932270125068) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 1144008874291871788) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 7896071241543333707806) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 85221547114508) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 7231862345302922264590) (lf 3490065) (lf 3490065))) (node (node (lf 8412526040113757855906) (lf 954868679756505152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026930679425286276) (lf 9297969755648862617644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792478765) (lf 137999850078246) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 7674584207470803320854) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 107212987154448) (lf 7674728331454972461094) (lf 13221798021)) (node (lf 61026049810471) (lf 1008893184392282128) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308436063486623812) (lf 9371810779537410097204) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 134705544077493) (lf 1108015261108060268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 25840603750411) (lf 136350381883422) (lf 1107999865461932102) (lf 25840603750411)) (node (lf 65424633258007) (lf 136353669611536) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 9371954912317672259668) (lf 6510338079) (lf 6510338079)) (node (lf 141304358953183) (lf 6051207673089068548108) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1237129) (lf 1135002774548742190) (lf 1237129) (lf 1237129)) (node (lf 4362592303) (lf 9371909846634584522782) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 936833944174329870) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 78071231610894) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 954873077803057219) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 1117002670293975084) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493627318318) (lf 138004279394360) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3408215) (lf 7674728322658879438870) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 109962102112272) (lf 107756837699640) (lf 10134610055)) (node (lf 1581231) (lf 954857684640038928) (lf 1581231) (lf 1581231)) (node (lf 48934106488855) (lf 8265006136212335362102) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204444672231) (lf 8559928836122088685576) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1225023080250851340) (lf 900827139132686376) (lf 9076861048134287851600) (lf 1225023080250851340)) (node (lf 35737953558569) (lf 9297915704756752678942) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818520) (lf 698136016694919176) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304224751841) (lf 882782497342423052) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12819095703) (lf 1008905279020367907) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 8264952085320225423400) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1130534358286712852) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 7231862348601457147924) (lf 3244331) (lf 3244331))) (node (node (lf 31338833158153) (lf 1008922875703066708) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248936173) (lf 1130531062973005892) (lf 17248936173) (lf 17248936173)) (node (lf 3473761) (lf 9076843001849941131286) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 7674728330355460833316) (lf 1335431)) (node (lf 7181017131) (lf 1144031961552699459) (lf 7181017131) (lf 7181017131)) (node (lf 130856783577290) (lf 7822320302841473335342) (lf 130856783577290) (lf 130856783577290)) (node (lf 16577896691) (lf 17180876870) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 139648916504592) (lf 17180590136) (lf 2885787659)) (node (lf 31339638579237) (lf 963869282075574288) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346960968) (lf 9371846814931498893376) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141303956283625) (lf 1044909887320539144) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 900814488306286627) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 9371729702649489375262) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 140746884317196) (lf 3514795) (lf 3514795))) (node (node (lf 24741763391493) (lf 1008913531129298998) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 137999715713060) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506491) (lf 1044916484390305812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 1071946878650351652) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 1144052854756982908) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 9371954891426951331886) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 138005084799064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 94567463469188) (lf 864780749256523806) (lf 1044942872669519940) (lf 94567463469188)) (node (lf 1098981675319574692) (lf 1008911876090232848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 1117009269242888264) (lf 2056403) (lf 2056403)) (node (lf 1711436586065690684) (lf 7231763265011608305676) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14429708439) (lf 819750800632234030) (lf 14429708439) (lf 14429708439)) (node (lf 499757) (lf 7822320294045380313118) (lf 499757) (lf 499757)) (node (lf 7315693637) (lf 1062934733606715404) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 8560027918612425900046) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 8264961094718503436332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389500973) (lf 1130533259983028262) (lf 8389500973) (lf 8389500973)) (node (lf 3227975) (lf 9002749780780306956310) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 107213926793232) (lf 91265371258918) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 810740295393411088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319301) (lf 9371846808334429126708) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 140754334679156) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671480971) (lf 1134993975838007326) (lf 135247849783366) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 136353803845648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321431) (lf 9298167937122211463254) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099197104318) (lf 738667309400621068) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269907) (lf 819754099167117364) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1135043456143425566) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 1130485979774369812) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 882783598196326414) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 1008916278633300040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 138004682096696) (lf 17114718439) (lf 17114718439)) (node (lf 3211609) (lf 82469278236694) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 116553870237712) (lf 1062957271447273528) (lf 1122313)) (node (lf 105564794618024) (lf 1135001672419213328) (lf 105564794618024) (lf 105564794618024)) (node (lf 103366625961301253300994070) (lf 8265042165009354391606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775440055) (lf 7674584199774221926408) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3422724115) (lf 963877533915988008) (lf 140753058463832) (lf 3422724115)) (node (lf 516157) (lf 6715389548831227346974) (lf 516157) (lf 516157)) (node (lf 17248821471) (lf 747682759421771784) (lf 17248821471) (lf 17248821471)) (node (lf 17249018081) (lf 1062926485121597452) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140077751713934) (lf 136351522775092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8265006128515753967656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 738675561106538518) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 8560027921910960783380) (lf 3457325) (lf 3457325))) (node (node (lf 10920724715757726105608) (lf 136353669611587) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127557309112456) (lf 1116991675311751214) (lf 127557309112456) (lf 127557309112456)) (node (lf 17248936145) (lf 1130537660042870852) (lf 17248936145) (lf 17248936145)) (node (lf 3195235) (lf 747687702794911780) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p29769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49261a582c4a48f138428352458c3e1a3291bd237244948e623b9238a4871cac3d187c5077d483e019920ea4730e4c91c51f388f60b4c8f95241869a0af291cc1f1247148fe06a8130a47315bc91c923d859e4862237c68105d911ae23584ad08dd48be037922ea417482c04747438e861e8c3f2523b87320ee291cd209078548de06d872f0f7d471e25e84b709093cee8e38f3aa46b0b3c0e85233897a1212918c39900a20eda917d2012412023e0c6808e8f6b1ed4228882b0fbe127a916c0fd025d48ae1329184a41348243e1522989ca131a246c73f102e1232905d20b0edd489e030920fa376483c3dd52258ad20f02911c6710a6148860319200a43f20ac3ff8512a37f06540f2503b8a9616822b6c18d00c2023e2b691be811b0234000808e8d83187c3608658a06740ec819521d8e8e1d4a90dc22f065946ce8d987b4a3fb00dc8fe503b8c2640ea90cc18d0ade07428dbc18d059e46dc0465217872606342b781d107860b242388692a41b1f0c90481cea4171e8c3e291baa4030e4c2b584750785417602d920d1cfe01cc03a90251f6e400482e920107ae40c2900d20b20620e4c23b920107854836906921583fa403a906d20d24270fbc818481190221dba8f6c2cf05521d9c8f652118aca0b3c8f691b1240d483690690250ac6016c8fdd1fb0115483e41487250115483681280331ef640c42b1839300b6474440488290f760f0c23b81531f6d482e0f9900ea4131fc43b650358022006c29a9035049b093406152078a6a1622900d2010b1148162c49203878248068d48808a3ff00cc0a98f7aa3fb0e442a0844f075147ee39587a30f8a0f021dfc393077d12361c987c1077d122e24584b5091947e621f8488a3ef11441d451f3a3e647d68fa812ea27f0e6489f48118f4620442c24ee1806a00c4770412b87260f0c09591f5858e1f028f9c56b08f60f0a8f8d1d100c61ca6407808b05df1fc439442ed85da0c6c17751ef808a1a528d3c18b234d47b60c691ea8e5f208439751eb8aca01ac0e851e9831a03f416781d1025e1dae3b582c7902e1cfa161c2c706260b0a8f3c6af09aa0d9c36791e5a25605c28f1c4e50909478609f84e90911477e27585e50db145961bc9164a3bb477462a8341175d477619b833106662eda8edc4b109560dd436e51d98cf61c4a331c35909ae467a32ec6630a3219728ebc6ad0172466c2df824323ab20d43bfc8190efd474e213841f015203aa8e8c5630b11473e2ac81bca39b187c32d51cb86e20b9a8e4c7a3102141762b1856520b9470e30f91c2a38f028c07546958146030a348c6910a421a520f3c57b03cd471642187a1861e1ec43d04791904e1e428e1c5770daa1a3a8e0c161018111062208626903720ac40d51af80c646ba8dfc2d103a146f600f8530a37715bc1e0c393078146e61c9806f0785207640b881ca36f074489d8724a36b138421051b390561c9a8d8d13b101146be1c983c1011246b63dd88290e491f4641387d0a3570c3c3d2883d0f3120be1ab83808e3320bc38c87f509ed0ef61c983bca35320a43dd4b7b85a22dea0d3c18b034d1aee35686ba8c431ad431084c6a34f0a9429d803f03511e4e29c83e30b111d9e17e876710521e4a8d2c6550d8d468e09f84e902fd0326277837b0dbd031606280130191468621880f6a33f465c27b519d8d66139c34586dca3030d5c8c0519b868216fc35f519989f2465e1c291958ff21fec3d6519386de1b7a38dc71b0ea9464627b845302c91b2635886c70d92187c2a78530a31f01541da47098e4e1c1e00787090e0d463627c86d1231720ec3f9518986f21b8239ec53b034d1c4e1ba86da88c31c4c39e445f88be1184263518789e2061a8c2c1950aea08340f15173801600048b951838c9e1a9a8c0c33707091f863af87948e1f1c3c3f0849a8dc31acc3704797902e1e5a1ddc399077545fe1cc819300ae00b28bec44b093545ee2a583b2a2f315441d95159801200048ac473990561ce28bbc75f101545d62ac8057076d4566087915909351d963ef875f90561d7a38bc7170ec902ae0b080aaa2e714e42c49155075145c6406916f902e1f828b3c2a918c51d468b387508e471d4439187f309f145b635981e70af215ec370516b8af607928b4c19503cd459e41e87f2822f044c08b802ca2cb1acc27585f30dbd1cee40b873aa2c7187c32c5159a2b21ce28b0c6b10d91457e41587b48fab20f43ea515d8e8e1fd23ecd1350fe91c6e38d87d8a2b7126c3da915990561f7a8abc78d104e1d2236dc6b30db545563da882b101520ce3c688271065454e3a68836a2a315dc347514f832e066419646bd8d5a1af238ec71d0e6a03da8a6c7a70e8f20c43a34737a2860e0238fc71f0e6d452e1cd839d098d452643d88770059120621e8480a28f0a3c8a2c22706960cb28a1d1350f4d45061ab8355180d44fe2aa83b8a27b1d7489dc8290ecd44e642187af87021c8639087ae8f0f20643c34783907a1e0a89bc43f08d144d6418882ea2670d641c2913182e644be3d2912d907a1d42895c8410eb31fec3ac483b907a20ea894c385224f20ec41e87a4a24b0d5c891c33522430e1405a911f8f5a059c3a6c71f0e99447605a911b82ce446607b91178e8e20c43994389817a02dc53e438787120bfc1c35115866a0592889c4d706b205c2888c405083d) (ReplayFast.packedGroup 6 0x20167de8065100a3ffc8028f73200611dc2b180fd077e2b243e082c7245a0b2409580d50bd2301a402c065059e201491c81f320523dfc8dd847720031f04163922c900b0b3c9059029204e3de4402902b228d3ef67dc8fb51ed23eec7d781f30aca46ec22491a91f66202480092071f793b96167920a814b02940604ee384fa061a76fc2910205301e603812718413ae62b9869b248920ae0f2883d105520a6397870a8b1b16340f288291d72104479b4829905220f62fe8422905307940ab858d02b2108c41491d708ce3b7c41e902108223b8a76fc0ef1dbe3b9476bc20b00ea099a41ec83d1dae407423b8ac8a03b056480e8f7908a22b1a76bced708223eca2c6c04b02b220a48eb83b7076a1554234458b8b1a14242c54ee59dae3b9476d8ec71dba3b8c3b5c1f3059e11dc3b5523d80ea40ca91cd011207a07cc801522b88c644fa912c54b076d4886277817e9b3f36746cf84c6a4330b1c00752178e0a1eca908d20d0a720104405915f075140ae800902aa41b14e42c3520ba37647fe9049212a3e31aac30f86a8a087400c9059042a3af12d425e8420a36f0dc417451a5880e00b28cdc2c90d2d20ae415902707a640f28b6c7c5223b1dbc0e7426784ce407e2bc81e2907b20f481383c9204120f61ee83d1203920a6255882890631cec007482b87d20f448144829895e1082413c06f242d04068a58100825701b4095482387b647c2410c1f1236d206619f911c902f15948ff48078ad248323b3c0610ecd20160f9921090070d048eb4801832a45b23fdc3d724b11fe6037923c8e7b062c39e47f18d5a466a3f7c6b1234906ae0c581aa8353062c0d441d3831a074a1e1c3930785073e0c681ce8d9b1abc36646d38d5e1b4a367c6af0d9d0f161c983c48d7f1ab435f46d18d5e1b423d8c3e3203d1b0634c86c08eb71ec43ad474f8f621d3a3cdc7fb0f351e8e3fd87f88e1b1e8c38647158f461c52395c7a30e551c463f887108fc71fc43f147c38fe21f0a3a0c7f10e811f2e40c87ca8ee320643b8473590321cd23c6c8270f191e2e418878a8ef320c43bc47c790621f1a3cec83d0f391e3e41e878e851b205c14647ed902e208a3bbc8210eed1dd641587748e0b20a43824513900e144a3f5c8050a251fa640185128fcf200428944a98fde12a23cfc7eb09511e763f384a88f371fb4254478b8fd212a2187c79f061d1dee3ce830e8ef31e6c187428d8f160a32112c77904491dde3bb82248eeb1dd4112470d8ef60892007c70d001d1c2e385800e8e0b1c1400747118e22003a38ac715001d48560349224a42701bc90c51f387b248828e7c193239d110635a8440a3bf1acc8ef51bb80de46ea8d1c15d2345469e0fc91a6a31f0e648c751938d66464a8bcc39922f145ee1cc917a8207057c08146278d6a189a119c19704651b6635986d88dbb1acc36e46df8d661b7a0f1c19503c507860ca81e0837b064c0de41bb832606ea0dbc193036d06e60c981b883bf06540ef43b587320ed22d8c6b70b611b1e35886c68d8b1ac436246c38d621b0a14dc199053506d60c981b482ff05740bf46cb8d621b2a8f5c3430d790ede1cc83b687670e641d9516b80f645aa8f4c4eb231146c603c922aa33b0dd48ce40c98d6603228bac39922e9451e7ff901d0aca112281cc06900de3cca812c02d0a46078a7dbc135005911261f1921283cb11240ab81e483a315940c691b103a107967db81e500da409281bc075032a082c13281e2a06b12bc212503384160262818c0d702511dae035818d245a1dac8f54f3b87c63cea80fc0411e75403e02583f8a00315449184f7b86e2451a3b7c7a30edd1eee0f9903483cb11240ac81e48e7f183412843b98aee497a0f2cf7b206640942b1900f2062079480081f3242a47a20f2d0252066403c81883d71ef6158c1c98449032a01d490a8fb701fa11dc8f983c320721eec3e0857b1052205c3ee873f093648b4225845308a20b2481b901f03ca15541cc804b012e0ee290ac157089147a67db847723d1484e020879322aa3cea8f6c1f323d947fe0f9808f236346c42c4516b832a0b948b551f3872647ca73fc7070f7911268198e7f242a11223a1c743025d112673f9033242611228fbc7f50f9f20c43e74f3b872214e48fb4ee182d6061a224d0311cfe40cc79d84710afe40941ff83930ac6018c1e184490f861eec80f87f11052203c3928589011614cc9188ee08e5345341bf46218726494a224c0370e521e4a080c621098e04042244f3b9cfe403c81280631e763edc92e91fe9e7739fc8128063206615fc1ff9031247211dc8008f3b1842099493143a987220ea291ac18d03a140d60c6856524693cee12990330ac60e4c73f806307861eec4148725011a022c0028ee1025640d40b580d51e75498e1338422a4c30d34196520d831a489412d920ca4bf1b54346505d81da02220f3c07b032a0b940f35035a06640d482e46c18a9e1b0292ec72b0f461f14819925b8ac60f0292cc53723a1495e019808aa4ab038401651ffa3fe022a929c4770785480e2b19202a3931cac8e48586a31317cc8c447ff8bae144c409882b0ffd494603591e8a31b13548c6524f86d20baa213c3990a96012c1db4423884612dc213476783e20b443b3808e8e5b036c414872c902b208440a4799907a1e64187524d81fa492e2288041021d)) (q (ReplayFast.packedGroup 6 0x10fc9144717808615147de82a50f721c5c0d44fbd88a20ea27d8c47707a20f0a7c1d1bf03c606ec7bd81b8900b15640dd47bba38a1b3201dc7bb20ea01d4105803b100a3ecc8679101079643a201dc7bb20ea3b5c885820b00ea00ec7b390e900d248543df872f1f623c9404e8fbd21ee03bc06d825303be0b240ab8f831ff13ef688087bb20ea01d41058fb3219e05647d68fb11e4a00e401d8f671dae442c87492150f7a457c79d8615220d3ece02583f301313ec601d8f670f7641d476b910b21d248543de915f041601d40ac8fad008a026440283f707e6441c88087b1219d20163dd9075007620127d7c55903713e0e01d8f670f7641d476b910b21d248543e082c702b23eb407e8069025e11dc8804f8181fa48640974f77849206e23ddc1571ff243a40ac8fad22021eec01d8f6700ce15bc31084770f820b1c91682cf21453ce631084770e1f1c3c3e04e7f81fa027401c83931cfe1882603c04903691eee88087bb180e441a3ddc7bb1dcb185487b47bb878e44041f483dd220e109c86741338c02443a01dcf3900e200ec0f48133219e23f4883804b013243a48808f81078e055c7fc806d08ee18843e082c7245a0b2485181f320ea09940ef4133a1461eec01d813320923ddc8838ee51e4a10dc20890f69eef00ec0f480490f760fdc2a690f7037209247bb4f3982b23eb23ddc03b03d201c404c80492092428c099c1f903d6441c8d89074807704cc10b91070076433c3dd83cd21d11eee01d8f39219d00ee0998217220e3e04105907500760f1c874902b1f0500ee02581330422412410b91071dca3c9401d853b2146082c83a8faf1f5a48ac0aa910d1ff20a9c03581a9227a1eea7d7c1332146085c8839101042241247c091a70ebe202c7c18c0787ae43a23b0c73b0ec104ce038910102b23eb4099910711fa433c0208c07009241242a290a3054a06a43b0873b249a3ec2603c07101320f1c79c48fd80960fd404c413382ae3e0488081591f5a11248678071009602648748393078e3b9479280391ff2122c07e862100da11dc60387bd0f8223f483a8707058e099404d81329e733ce488391b120ea43a48808c078ade055c0ac90a31ff2301c7d64f399e7244027c0c55d0aca40dc83a4f39a1d2158c7d74ee59dca43dc7d98f390416084483a90491f020fa48804f818a7615942c38809203a43a279ccfb3014601140388099078e3ff4824853b1f02433c1cc910121d2158c2c388092352407431090751ff206541328f3903bd3e067fe904900e2011404c83c71f663e047de90750aba40da7fec0451f83028c7e04fb3814601147d94ee5814601147728fb39f6641247e0c24901853ece0fc90a29dcb01c40228fb31dca02627dec0430a76161c405875f034e08d48f74fb3883a442c2af83c707e643a486791011f5f3ebc8d486211f63055c7fc4faf8a7220248e84ee5841641d41089049214643a477283d722013b9680e8ee50eba3fe48d381551f593e0e10890490a7616227c0c565241a202c404915f227644043d88fad02aa428c9228ff89eef10447924f758aca07d40e74f7380c207d492b4f3f95be2b942488ad684d709ac2bc91689e7b09ac80f4f39805a051c075413383be03ac164816b02653cde1b982ea825303f4094462180da188279ac38f030d3cbe3bf877a9e5313dc3c587f483a7074c402c0750416099c211469f8af6078a2c6c22f0a61127e2b1853924090ee6276817e85b345542c1412b8ade0e4c033818d01fa010438380cd0255074e2c683c705b20fd40e98f331e7a3ce479b90390ade055c797847707861f048b781590936114479441d38b1a0b641fa83c703a63ffc8018ffd00d2055c7d78477077e1f048b78159093611447b941d38b1a0b641e381e5077220148dd87c50ede1f04163856f0726019c0c6815702b2127c8088fb91efa0b3c02080fd03a640c438a449fa3761f143b787c122de0b1c2b780670d3e127c7ba8f69059e11dc7d8469f9e6a11dc56f849b089e11447c0869f1f053cd63098fc0900b16341e391bb0f820b1c03383f52042055c0ac900b1f663ddc23b922c893f1f048b784510862127a1dcc2d90c2640ba16cc2d91e7a0b642c683c72006409c4029003237646a44048067207a48e480888070b12410c81f8537208a0ee482042d98b1a0f1c16c8f331e7e3ce4402903902ae3cbc23b83c30f8a1dbc3dd8f349f6b45bc3e042d98b1a0fe402583c705b240147ff80690ac60f043e091a922de202436090070aa2055c7d7847722fa0eea3b5c4cb0d850b662c683c705b2404c3b590289f6348fc0e9476ba3761f04163806702ae05647dd8f7f08ee1daa360c5350b050b662c6815902ae019c40283c71f6a40347ba8fb1237611dc3e091a9058e45bc404922d09360b6422584532032405c80d85830d8214d480a4fb5878e07cc7da88091f793ed6033913b23521eec8dd8fb4a48b01ac3dd52078f3a1d123dac7b50f61402e7d982cf2015451e2648466a06740ac2c543b98c3e1a641dc502b901240768d491ba9f7b0f1c2c5482b89da0dcc0bf48299052036a402c5650ade40a23b5c2cf2459163641e876b00ea163402290328ed720ac2c6815702b220147978f291e6a3cfc7998f3d0ed63ce2603c47724a1201621188051f6240347ba90111ff615bc23b80fd159204ac06a85e91841) (ReplayFast.packedGroup 6 0x12ec0b0815d04d203aa044c0891a7e09240278161018d022621592f91ab202240d48dbd040a34820d4c08925f6345c07992f91ab210ac0af8161035245fc97a41a980c206fc03b882081134bec68b803101e64be46788da525e6391c1f681fb0a764bdc6de8061209206a404452f7a5f235640b0815d00f209940754d2180f2099e1338d20a5e74be46ac92f3236236f2979cda525e64bec68b81ed25ed4bce97d92f31a2d4bde97d8d1700c200c407992f701114bf60f68088a5f74be46ac842b098a12ec6ab826984d2107a97cc0cb0856131425d8420a5ef1c948d491bb1c294bd62088df8a5e70fac71c52f189ba05ca6abc16102ba01c407545878a6a07d42c34d21898a12ec20f4d0d86861afa67bc77f0f5533ce67b8cf301da03bc6864cf399e603c46994cf799ee34840798d56a5df05740c348219b7a363c70a8dd91c5215bc1ea8820906320c408752ed8cf2121282ec47720b94bae2b79250a5d3154402583f3076d4b9e25d84b3098205640ab84671aca121c6c18dc91b9a374422892e588ee27d2971c15f02c20e64025802ca5c31b8c36352df817a29d296ec6390c4d44ae26e912a837b014c0de52db817a29b296cc06307854b5e03181f701154b560f8808aa5a7147c2e752d188ea4172967c3cb1c71341e6838057009633f2683cd070092366a955c4d725554b362ba81e2a4030d641c147ef899a0d343f7470f88ea1c3c90052cb817a059a964c11902b54b1e24b8acca58b02540498a62a5870e74243454f8aa2153c23252c189d21a040a784888f531e443d445ad8d6e05362d684c6829305240a6802ca57f1354357878a837b0aec0de52bd8b8e170429852bb8c82194c29852b989a6135465752b7a54e4ad68ae84f6a5674a9c958d15d09f14abe04280faa55b12f425b8488a55705cc122c75109ed0906122830304814aa641d912d06ce4a0c0b985d1019610a28f3c4e523c6121c332811f23cd4a9e19f80b502cd49c61999270837b155c0de52a58b361aa2951c67909ce1b72950c6eb0cf2477a94fc67923d14a760ea82eca5371bc494ac5e725294a163459284a533316c1798c80a52f0dd4349529586f21b7a949c3812523449c367528f8af60782946c21b10054a2e2238102a5130d248b0528780f2077a942c14505d54a0e1b384dd0da102ae20380aaa503154c0dc51d5820a475293fc649057d49f62759192a4f7154c0db52798d5e1ab466752778382097293ac7810e9a05a2939c1b70aae154c36552718436090a937c5bf0d7520ce3188832a4db1bac2f391d8a4d71bdc934c6490d8d076e0ed91ca8b931c443f545c38b92170c29852678c5247aa932c35b0d9d498e17c882ea4c30cf431886bca4530d3c914525f851e0b0292ec7370d7949661c091430d7d494e08c846890670cf441986bca49b1e443aa5229899648a291fc555076d48e60f085ef084548c62bc81e0a45720ec36844438886040a3e9c74f0fa548a637d91aca41b06b415f5205887e121a8eac629058147260e082dca38b041416151ad8b9645828bed1d5047d45de1b28367162544ae1b386cf225605ca419c833056145a63cd8840a2b719ac3675107a20e105a886c339017a442e0868168a20f1f2c3a551018aae06da87bc11f0cca0baa737c0bd0b7e39bc77381f71dfd43a62a681b6a14706dc0da85150022078a83ac7350ead417603083d90ade022c8d683c29eeb1144020915b07511dee83a82a70fc1197e32f8659051e4982135c07904d506a629d80350e4e1c943af913b0e7a06a47ba8339043615940308f75246a0a0c1ae82610f0e1dea79ec0791e7940fe2b287929f8315648514f838ab2015c7c14f6780a6155c15d81ba9e4b156402b83ba9d6b1e9c1c1413384660cb201dc13300751cb6018805d20b900ee01d82ef101e3f0481f91070e5a162a01dcfc11ece3c94396803b1d6a433e05b808ca147015c91d50498062157c07991c901113f0601d8eb5207e3f048834f67a07e441c01d8eb51ece3f061f791008ec31d840d44fad84b63dd27b3d0e91ece0144027804d219e41247d6910b207e441c01d8eb500c6157c87b903f220e14e439687632052428a7b3c03b1d6a018c885872d1f823d9c90a87c50f861cac407808b207e441c396803b1d6a00d401b80332092433c7d685590776118c88087fb22193f0601d8eb522d200d47e09048a2d340fc883803b1d6a018c885855f0e5a47ea8aac54b07e248c2887c05524551e7e3e5879ea0eb0a9c2a181a8a0870a945b95041879e0f0281cc119058140c614782ea8fc31f8417e47618ec2043a80ed01d0e493b9602892248e5b00ec75a90312072441c772872d1e4a013c820472da072441c01780110e5a41d401d90431d6943de3e183c08e5b00ec75a91b1230a3d9c129805d013a03b4043872d0e4940e601d910f1d6940c6885803b1d6a40e4792903122aa3b96880803b1d6a0fac7725031a1d200ec75a90311ece43dc8aad107221f07f485150f780763ad48d89075208707c48515031806203b4818503980763ad481c9041a09207dc851503180ba40c281fc613221d40e685181e900763ad40fe910704923ff2818d215235a021a814c041054a06a280fc06b059e48d280cc5570375405602183cd035245dc8e8500b851e0dc41755007823244da801c13902053ff62a681b89ff3))) (q (q (ReplayFast.packedGroup 6 0x1f40fc81f31b2d01f66cc81ef1b5500be0228049009600bc03e808f1b0635946e88ed71bba157c0258dc9005e3cec1f187b3235218846e6408f809201fc0fc8d7f1ac2341c29c8da107c63dd423b8d9c80fb0c5c19282bd1b1635bc6ea8da31a7603f41528df50a8a35bc25984c108ce38d4925845108c22a743b180b5035501760f4815f062e12cc19284c102c201f46b78dd500ba0af46d181eb054a36e40ca807525c600b46fa84671c6a11444b8408987f2026203ec1e902be058402e807d03f207bc6d5819500ea4b8c973802c80fb13140af84bb096613040b08d7f1ac236640f98d97032a01d4971802d08ce366c9618da108a24b946cf405d809201061259280807b0224714803d0082369403e8d1707ee391c02e81f91bb1017601e80891c5201f468b8e1507ee391c02e8df9008236942a283c7011e457c40591d0811f00f40448e2900fa345c70a83f71c8e38e402e8df9008236942a28043078e057c1d48fbd089635cc023811d053a405203ece391c2a01746fc80411b4a010c01e83c70976130403e8d8f090e023c96b8dd8811f00f403f805d07fa38546fc80411b4a151402183c7062e12cc393872522be46a48fe83a923e61884729844b1cae15a42a4861f0d363ae472886590daa458203ec12b1c2a018c02e8df9008236942a28043007a0f1c0a98d731f7a46cc92b4041811238a4020803d0092017430a83fc808301746fc803d078e022471480411c8e0fdc68b8e15006e018c03e808f1ece07a4104808b203a36f2047c03d078e010472380891c5238e470a83f71a2e018c03e8d7300ba37e4228808f098212cc233854d062e1c3c72b861f0cb218448b0408f8d361c3c01d407d8082391c01e80891c5238e470a83f71a2e0f1c02e8df91ca647f43d991a923e6395c3dc872b0f6e45bc2278063006e376496a808b093636f40f48477024101060c9805d1bf200f40af84bb096613040b0807d1a2e38e470a808f1ca611942278041012205540168d8f25864b92020c03d00fa345c71c808f00ba37e470a85630a72064c1e3815f062e0c940b08d7300823ef422487b303d246a43108d8f00e600b428d82c10375023e01e807d1a2e38542b18e3900ba37e429c83c71bb2023c6b984491eea07a40f9847508ee36f472b8121a2d6363a047c0971ecd01f602e807f0afe0ff401e405d83ae0224714803d07e6345c1f88e47011e0224714803d07e6345c0188e1500c60fc47238563078e47ea01ec03d024201746ac807100f9020e2a182ab0ec10176090803d00ba363c039807d9a2e09a470a405d80fa06a4090805d1bf2020c6908d171a7e00e441341a98352385408f8dbd09760c7c19284c11c72121c6ec82e708ee0b3c557407d807a01f468b8e15072606a46de818d00ba37e402d8d211a7e02740ac8e391bb235cc23b82cf1f01075e6908d3e80fb06a408f803d019601fc03e41a9824200f40448e2900ea385468b83db0e2d048601e81a91c2a0e4c03d8d8f00f235644908d17104201746fc805b02ba348469f803101da1cb404e8a5110ea298c39381d70e0e048455541a99242345c410805d1bf200f46de8b411ab201dc6908e151b1e34fc01881a8968336f44908d17104201746fc8e150ade348469f803101da46ba490c82102ba00f402d84bb098201c403a80731ab236f470a8d8f1c72121c2b784770c422d0456487c501aa4472410c05d1bf200f402d812b1a2e01c403a80731ab236f470a8d8f1a4238e40ac818d0ade34fc73f8d728257023c4108e46811f07f46ec405d80ba00f425d84c1011e345c038807500e635646de8e151b1e38e4243856f08ee188456487bd0256209e0ac8d72811f37640448e29011e07f438bc6151c8d023e01e808f1b7a00dc02e805b01161c948d48e39007a01ec6c78e150976130423b8621090e158c5c1820d1c8d023e01b805d007a016c71c8dd903e24b54393872505de457c89d91a9101e38548fe808f207e394c72b8e470ae6187c34d882680bb4b3c70a403d9042391c4908df9229233c469f88211c8e24846fc871720ba356404e8539007a0e44194831722da345c07692df10ea094402981b11ae62a6c08681070752017490b516d8e2e24846fc84b319e234fc19483170982011c0248e3908ce35cc1288451017a2f4a82ec0891c5205840ae841d01d639441328e150abe36f41e6806f20ba07d40f78d170092369238bc9211bf22084723816102ba1c5c0758e1504ca158c1e68dbd00de41740f481f50132345a38bc9211bf220847238d590e2e45261e68e148e2f24846fc8cf11a7e057c0b0914901da345c04c81e90422056471c8dd91b4a1c5c6b9492199e234fc4108e470652057c18b8161073245fc128916d005a38e470a83d7229202d449051c1816a244a82ec16102ba41728b6c16102be45fc6d288211c8e012c68b81fb065233c418b82511a7e057470a856307b6018c96f80ed1ab24176075825304ca0f048b68dbca09302f4537504184f6061a678ce151042391c2b18d211bf214e40b080c1018a00bc022804f046a345c6d2806303f6069c678875c9a4301448e04cf1a3524102410c0890c2a38a2134c3d91c71031e02280988113131425d842b084202246d2842b018e01c468b80791b7a07b470a842b018e01c468b80891b4a00d403b8d8f0353417471c40c7898a) (ReplayFast.packedGroup 6 0x368e6d192fb066e4d7c1ad9314a6bf30fc8c087a70e8e391a97dcda3066e4bec61f92ff86b63ef297dd2fb25fd4d7621580f8a6b71adc115832ca6b30d2c0d9864d057d4bee1ab92fa85ab44b43c182d50f31475626e91d4a6af16643534fb782763eda9aac0710131163633d858ca6a74c340b24da38bca368a9a8c64d0b2a1aaa8b6c1b30c9a0b0a6d1cda322d94d3e27586dea2db45b44018ba6a2db0cdc8b64da3a5fe1ae46d18186a5ef1bac8ec4da386960dd414786b302ba463409e914f0cf61a2434283a925ee06b46d182bd0222045408c92f90a36196238ec71d0ead12062498480a69b166c13f534ba54e2f829a4d2a716114d1e9538ba6a68b4a9c5df5343826a110a97cc0e525f14d0609384db267f0dfc99ed12f02e14cee579915b171d4ce6140879885bb0c3412b82dca4ab0d8c0b940e781ce495299bcda3266b0af4999c629020a4cc61a1932902c94cbe20e83f8a5cb038c972532d83620454161515b81aa0d8c8ad52f7904204f497b81e2a4734a1c91c532b8a864ca68a991eaa64f49c4992c77f0e954c8e19b8fbca6432e4c17b8c8ca63f1d1c0b25315870a1e9c3a392a726294bee147833725f54c761c2931b9ab21e9a98ccd590ea54c5e03d81e2a62b0cdc8b68ba6a627196416053118cf61aa27b9c3371ee63232987d30b030d4c368a68384a61704f46905309a25e0e12983c7a7070d4c161618d8308d54c0e2d88530a603025c08f815aa5ff0cdc9048fbd9f7a0e1297dc3850f4e0d2c6ac52f981be00b2400c1e710024bde03c83a8a5eb09ac400807b02fd4bce93386a6a5cf0a3c6ac458d89d61b72194c323062a0ca42c652e581ba00b2971c2930c4d4b5e15f82c100a606e296ac35507094b3e494892d0a614a1635f9281a0ea20e2113c379231a089c0748d2104de45ac136526f880a16c292cc2910059494e9468c16a447179491142d584ba0b540b6472d86821cb49535237868216fc35f88370e9a4b2a911c0c9030d462e344918aa44312f420f458da29e1634196520986ae482290bd14d070d405619b9014a41b0eec200520986aa302a8fec39907f1475606a8172a39f049c0b651bd8a32145434942c59c720b128d9c39b083d188e3118530a35f01d40ef40a7814e08ca8c6c4ef06f61b822f8c5f10a61462e34285309c1316fc704517fa3d60414314846aa2db3ef48c0515b89b605ca8a4c35902e544767de838290070cdc3f8880310720c2483ac721070941761b9832ca07f1dfc9385029845616c27bbc04f1eed40561c38fbd8f4e3ec63a385429f5f049c26d81709f5b04642354f83906e3e063a685429ee70d548904f3b8f4e3cde3a392a69cff19d42ee4e57a54e1d3c41c87f09ca70a3c09e82ea9ca3454c9534e47a54e2fb271cc32304a138d608281649c53066c1204e158cea19fc2984e098172090a6f4cde90c3137e62ed85e10a6137d61478f369bd315dc2ed85309bbb139421245e3886e18622eec5dd0bc614c26ecc3c92405375602b80be9ba31abc8c64b4189c22d02133c3ef04cd08262b7820883af081c0eb45878aca161a6e6c33724b1372603092d49b7b0f6496b4db980d248da3dac3e30f69127e1e6849e8abf157c3604dab86ea4a126d2c1f3207d368e1a5920c9b430fbc7b94d9f809a02926cec06d1f61366e0308fac849b0144126428d83220a32112c18f04491c360c7870c8eef063c3bb4775831e1dd26ccc33f2595358626e8d609a770d8469d4807869a201a6cbc34302cd19de27586769b1f0f948fe4d8b868249ba690c4ed1a41360e02b8fae884f0fd42134d7f80ae473a6b9c367225a20ec26e8d6102e235be332811f091135961c1914d259535861b386ce9ab30d0c3a3913502ca47548f54d3f869a046432a82c09a7713648ad4d3989c60dd436e4d3789ba44b441d817105a61b3a690c37701d205fa68bc4d509ed344e37991929a0f134c27b4d038bce1bac0644cff9a7234dc263482b829e20aa67ec2f7070d33c60b9907501f12d0621c8425095e141a418c09d007220c24b8c4f71243462c367487589de0dec36e48278c9e494a410c13d06e60b9a403c6490d891d8e2f280c88cef17bc33b86d88e2f0dbc38b8c990de21d8c1b787171932138c391476386de1c5c64c84e306f230441bd8b33157203541a984ad0996327405b834302ce1d14896817302da136c08f8c97091219e464d47618686059c396c74f10721afa393c6790d491c8e21c85068e2f0dec1b791868a8b1c8c0b94543816e059a262c677244511861bd84ef01921b742ef922287530dec910432586aa086c1bf830f0596097216cc0370a72208a134c0350a76208a133c53905b247f2127c57b237d08263109209203d075e03a857b1f05074616781d08357191c36341a98352383470483dd1bd106a60d48df107a237b20d4c3cb0792388a0b0c06f100d057e0218545034d023e01091bc80bb1514814403d809e0172017c03d0c1200ba03ec057008100be01e802f02c2023c03e815e811f340c0478d1282c300bc0f480410c1e04840f4801104cd04860908d1319fe07cc681412b8d160bc2090c1210255057e6ea81fb1b3101f60fe807c825737540fa8daa824307f40f88db8811f07e40fe8cfc80fb344c0fb8da280bb154c12781b8805f055c0ac860900ba0124017807d1baa368c0f58db880fb)) (q (ReplayFast.packedGroup 6 0x2dfc0be8cb5026a4fac1b9817b02ee31dc918928f03be46bc245801b002232a43358423086e030464c80b7010a39c26f4c1051b3f0d0c0b2417d84f24ebc9f18c17026a0c7418d93b706962dfc9f5837302f605f463b81c119624fc46cf824b1f0618a415f4d9f826a0c6c9ac93af0696367c99682bf0582092408c8eed086e16649064d9f826a0c6c9ac831d275e0d2c31e9267049237a415e86170c02367a933c64f0c7a0d2c12881b127dd37a609a831d275e27044de831b26b24fb49db80ad1b2e1d2c39a8de9085610dc93380faa7e34d641a58159057a0b040d88249049618f432793ef937a27049f68eed086e37a430084229bd337a43544eed9942326491d80b707423bb29f6c5fd0b1e1dda9f5d3e3030d4fa69ee8752a7cf1114339863d25c51dde2e1926f0a611c2e3bb870aa7cb0d0c2a153e3871604d29f0c5f304d947961b384dd23ca4a0a9efc0e904d904d61398134a7bb0d0c7d853db851e0b9a9ecc8390d754f5e41d8d3aa7ab4be41dc46d78d261b5c90253d3895612bc214532b8c524caa3ddc665051e1eec9b78af30d1644ac5cb533b8cb20afa98cc4c308511eee98c933a85970b2c3dd53d189ca107a910c4e5244104d613d8134a79f379c72781f91b514f362bd807903c539e673c8f6503fa3d729e5c5d108454f1e08282bca78b15cc34753c19b2e445c07a53bf89b60d9c69d812723c90ad615a832ca7234be4148832c8f770d7416882550f754e360ab82eaa5f718a43535267810a326209ac18704f204d4147813d2782208209ac279277e4ebc13c8b7f182e31dc9e393af276e07049c68cb1196a05744de89c10696499c0d8824725f6185c30091a50522044409a93c4a34b13b497c817f084a04ec8d252fba0aa3a2404281fd193216648395267a79213b44de89c10696499c15e811102a604549c85267937a27041a5832305221cfc0568d970e8a1d3c41d88391a76499c654932d25f54f2682a8e8903ee40229c6d3af137a270465886eb27194f1e9d7834b279206c412389bd13824f1a9e4d3af137a27049db834b02b20af416183230c523e0c3ab8045278d3e0e1a185b31f061aea9e3c15d02ae05641dc92f905224f1608184bf06594f0e82a9009058607e434d9072a7830bac2bd81e300f20ee29dfc1df250e01ec1dc53bd851e19ec17453bb8ba21b7a9dcc6650da54ede9d7827b19651b6e918928f0db54ed603a869ea76701d48df53b1878e16229d7c37d06054eb633d8874a28b0ddc8a253ab8d02053c17553a1a4624e829d4c4130d7d4e9e11185d304bd4e968eb8486a7474a3c0ef807b09154e869438422a73f0dec9cec6eb269d4e6e3d39180a6f34de46475399866e1af29cbc5e50dc1368e58491d5174d2f665ec8bd5016e368a9cac085016a2f529c9c5cb0dea201a9c7c335271d4e4697c817ea71f0d6c9a95385a63e1e9a9b9c1531a41367e6cf84248d9b48748ea42dd85ba1b3298ac33522394bfe19a8166a5ab10ac07d4e398c9e4c12675c64f0f0f04641614757869638e415e43038606179e19a92fe860733ac18187870bce4e3c5f68333069a192405a93730f4e1d5c648828f05820afc71a819b0e961dfc11e830907091d5e9c78bed26e61e9c19992d48bcf33ac1818787271e179c9c28757262a32429c7c6e322c91e1e1818ceb0bce33b41bc8787051e19ec904c2eb027a061a6d5c59907fd1e1e2f38c8f0eaf0d549bd430399d6179c904828f060619241a682c1020a1d5c61f833506ae4d4a3abc6e30cf6476c363430399da30f41ba8dab0cf60d5c66f82eb05d204f40df8b5b01aa456c3ab912d0f0e1e9412e830307094e369a884618192176423052af885e4aba910d221090d4e2e2f585b0a70f44b406a82d5094a05ca9c0c335270d4dfe90e8542a6774cec5b7537da2961b2297ac355066a3cec1bf480190024bd48c64ceba6fa4dfc9c08ceaa713021407a53858d661ac4676537fa6fa4dfc147938527161ac41a69389271a061a9a7c5e5269d4e361ba815d027a032419683a90bb2029a9c2d37d26fe0a3c1a5938b0d62172c36282790c82194c9c2538b8bce4df49118cec83ab07544105389987e44945f6538786ae3ef29c2c18702ba04f44108373065a0bac2bd822b011e078a9c1c6e522c94dfe904937d26fd359619a8d64a7034d940c3537fa2ca33aa9bec5e719d61b946745209a4124dee19a8fbca6f32e540e08c3ca6ef0e1c9bac7a726e71d1c9b8c3350a854dbe5b780d515e54db60a8815aa6bf4d8c0c350f78b3e1aaa6d1c42f0742106a5acc11f05cd179e9af8da3066e179c1ad8b59051e0e141b887a50f4e44b441d874726164d2426e8cfd9ac243dc0b84b598bce4d7c6d1818706b60cdc1c287a70e8e1e9441d93451a764d8c9a545e79b46179c5ac828f03aa20840c34b59a6be0cdc67e8c9116b2391a9b5c11905224d0a67ecda326be061c6818cfc9ee708f40cd82c299fb3dcc5f44b5986aa4c322f3d35f1b460cdc67e85e71c8e1d1c3d3838506b24c2c5ae45e7866e179c97b930b26d61d1c3d3838506b22d629b5c33726920d647de532186b24c3280ac7a7070933f680a8b971922391c8a68cfca02b061c681932120294da60ab83a9030d4d9e0cc9258a6cb179c0645363827e34829b0c41520f1089e2f98226a6bf09cc6d15315a5de3dea97dd2f92345) (ReplayFast.packedGroup 6 0x2e9c4a9894f095e12ac2e38b1909ba0d9c0b980cb0b9238a415f45c9852637e43078424856f4ebc15b41cd86b60e120e5c1cd0396172216ec35d10761e3c16e87989c6b02d43ddc21b04791dce3a68772856f01dc09a82b71966305c5e586ad06824a9c05a821b0e8a1d2c3bf823d03360b0c08a81110f760afc18889bd138239c26d5c67b05d51eee140828f0f320d7463b42b7819e0ada3c8c5990d550ade1a282b70f7606043c848d1867e1d143be8e351ee51e4603b8135033e234419f821b1b560a0414787909b5702d46a8c33f057e0b040cd81331c69234609a8be88f771c0415b834500ee04d40c087bb033e0a0414788d1067e086c3c8cd511c8e2d743c887449aa30cfc357825f8f32097a468c19f17d62fb49f48da2856f0adc61d47bb857e0b0408a86ab0b363ff215bc13500ee1c045d38c3d018a0adc0cd82c302b21aac304859b1cde2dba384c303182d01de38480770606192465847b5826a0c0c5e54795866a0d6c890470980ee18a409a8303196606845e546cda69a186203bc18100ed0b861ae8365192101de03b82e10e121e543da88d111aa1b323dac6e906de086c06a825f04c30d8c896878302e6098426893ba8f2b0b8438486530c820d1437e838b04fa067c10d86b1067e02d495387450e9644b43c187350efe090c11e85b322c212ac25784b3229e1e5446a8af3255e2d0c3da825d03da03d23dac0cb1bf210dc212479581aa475412e80f503da2e5a3c8d12d270e475464847098c9230ea366c6e9049e49f22d7c28f249d0bee1b7934e85c304d43248be885ab1d34420425f867e097a145c6290341022e384808a84c74e1c12fc7450a8501de13e807683434ca49534133a64a08f203bc18100ed048605a93c080ef04841a28077051e0da415e81a10266054c14793db279a0baa0d0c07706d248c2099c1350c5216bc099819f16d22e5c57986cd254d04ce314825f00ee0da42d781a102420d1414782bd0c5216bc0cf813502b2054c9ed81bf0265067e1b1836516b904ce1458133084617f41ff8263033d068609a862901aa2d6c994934880ef01dc067c36f246101de0908135019e032c94381a1268a0d7416a81c100ee05641c793c8814f029c1964133885610dc17d40a9898602a4202813284c717442fc82630f221e24170875923a91e467378b0885f703dc9ca80f882a310dc6d5407782420d1415e8293050204d406780cb03424a1c03b838f02a24d141ae80cb05aa07049e442e19cde2fb20cfccc905f64e220a8c0cb03424d141ae82d503820a2c03f807102ae03d407c80eb085602a40cf82e102a24f448a8848a85f702d45f5419f816a2fb20a8c35d23aa067c3a9866b0e8e4d2a03bc121068a0af4148829306460664067864d0e020bec0ad807702a203ac272802701521e44354867d0a62176c2d8860f22211e4630485fd0b1e4c0a3aace851cf607e474342fb826a032c0d0934506ba0b540e0928700e203ac00980990b324f0c35442e1816a2c220cfc35d23aa1d4c3aa87470f224d2c09382e0819f097c0908135019e06849a2835d05aa067c0f08575235e0e3c73c419f83820bec7a18f331d7639cc0fc81571e963cc430482d31e9a3d3c11d869b17d1033e09a819f268a0d74067419f981630fc1b080cf826a4dbc3ca920d268a035406980cf033d1e5631485af826a3e0a17dc1c11e8607dc799428b8e661d1c398912d2692475472341a1981630fc1b081a084bf04d406241a1987e2c649a3921d25e1067e0c581c116b62c244698b5d26921ab41a1821b033e06843a287990f060a2414593a704be1c542ea85128243060409042b7987a2e9c2df8f5a82430e2c91885af0aae04d40dc8013002203ac15d8049009e0e2c15b8d8303360d143148f83241a0bec09081e30a42147c32c82330cfe0cb426084b308cd19fe25f84b108cd048609a93db05d2051430f868d1d72147c1198795024219fc6a8832c8f2b1eec5ca467f824239dc6a7832c85f70df438082fb03c6461433f86a885f70b2414e82e90d360bec7ac8f2d1ea61ed47ab42fb85f61e548af8eb71d7e39dc05a8b689cef07cc0f88e769d7f3cac7a28f4b0f623d2275bceb71d863afc3d88ec08b5f155c09a81b9002600440758049009e0e2c0cd862903be16bc7a392318de64d3a7a3cb931f0648349a281c11e863d1c30a92308b5f04d42ab81b90092013c009801101d60aec00a838b00320adc6c1819b03260d1431e87010b5e4a8c9b645af83be16bc2d9860f0c123d6c906934524ce3af47a984111ea93d6e5d39347016a1d2c3bf82408b5f077c3148f83241a4d142d792671eb63af420a8f529ceb03cc73a5345a68a324459793378e8a0d9489691d4a4cf0d7491882d5972a2da457986ad06864a9c10d82d50e8948c60e08f4b03fa39ca906c0d516b64d2458483430e9602d410d877f047916be30a858f0bfa33cc298815b0d6e054419685af1bb93d1e75d8f4701e639ca7c1cc3d174e4d1c3a788391b15093e2f5824e9ce339c40c34eeda22e03ea738c15327a9076e276914a828305040ed4135826a09ec9c9830319610dae27586df0dba17ac8c5424f8bde4aea0bbc34b0ca617343624163816e058a09ac13502ee0dac1bb818682fb122c03a824e82ef04d40bb836f06f6061a0bbc13506364edc1a58177035a4cda0bbd3e3275e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a420f84bd0eae09e4054810310020864049815901be0b0c30f86590a3a4be47db8ede82071794275918d23660a3c344813d1042065481b939102b502a625e80e906f6057427591b3032606bc97c829101520ae40ba81028eaf1acc27585e523660dec074827f048e05741a5914f01be4e443ab934728491d567408e8d1cfa07bc0fd87549d1b3a040fe81f30ea939f673e81f51ff53a067408e8d03d607dc3aa4e8da0a207b47464e81a02640140f88e80a84b05d40ad5391822a5092123c15d0696453c12381b12721509608892f8a847155432c42c58696014402a82c4a80f501c6555421827e121aa0fc333066e24caa0ecf53155149668a792590659506e3d184f8a287450c1c35419a58e2b5aa0bc4f11e7d505626b84f8a677064c0cc933aa82712bc20f54118c524a0619b928127312d4e5a9849116994cee297851d2675151626b83590a89503e651849719352cc617b8b30a5570d8c955540d8fe2296aa05d28d160150261ab91811b462c328e4c35d2391501e2488ca2a80b12f421453138582187c989540382ea4be41488442a62705e4989540186660cdc53f53ff89a611f29fecf5527f748747a952d7803a004408e42db86c60b6a745c63b1d15493e266924e96bb0d6c1ac8b5c805f12cc96b802e9e8f04347a38f5485b744b43c7879902da095416d53f985064eda9fbc3b708d5023e9d3808f0a613cae7958b7d16ee0bcc5bf4623a296188c26353f585f232c2047c08f004e03aa14dc29b06594fce2e686450d894fc618886c68c4b189414d42df85060d7c16f510b8676442a9f7c19d16fd4fb62668464a30b193c81c42a1a30a0a840b451d5823e472a776c0b71dda150a678c0d519e144861b291d4853f0ce411b82a7053e448293dd10124f61b129f5c28305614fa61a481aaa7c71e946d14d7389ca35ca9ecc33106662eca16ec6af05b94f0e1988384a78319cc2228484a77712fc08153b784360ce43bc53af86b24dea9d6c34f06594eae7a287529eb33d640b242b186760ac232fc5550cbd0ac61588f54a74f009400f80eaa72b0dd427593950bd61b826a8c30d0502354412e53a58cf247e29cac4eb0a62462c2f786e0a06b12ac81a4e7186b639c2983c2f3260d008e011801501814e263a3927ca70f0cd41c242b38c520aca93ec33b0a8504c61a1836324f904b609880090259486e0b291eb020a486a798c3351e614dfe3a38f54a2a73d548a99260a6df0e148a68f54a38b1d1c8e2536d827a0ee2421c34310854bee33292faa69b4f7441f4843907e210c9a5cf450f5d107620e83b8a6931a0435441ab899a06aa158c10d05614d1e02280c0a68b0a54175532986aa0d6c6485325842e1a9a978d12d10763adc94180cb25e14c3611c8798a5970cfc98692caa607191c35252f18ba209b2970c13d07514b5e2d99288a4fb4dfc8ea4f819f021e027dec33b1f79447e88f83848d9b10ac2d986cca4cf191c355524f8c8e1b0a926c3571ac948c637287629e5f1b8c9d642a1854a0a84797823ca30b0ce48c2521b8c5244da2c6c3750b193cee79d8386a41b1bac9d651c58f4e07327a2c3431e8946163a2874b0f321dfc8afc30d053e08f28abc2130d5544e6083810b0e2944863d093d8a0bb4dfc75b4ffd8d0205142454faf8c121aa27c2c6290d4938d60ce8e349f07051427291f89ee716943854f5b82ca406c7acc2ab23d53d5e32586aa9eab0cec0868164906704344194f5386be3eba7a7cd730e893d3633292649e970aac7c24f4983f64282402c05710093d1e3a4878d05593d163a3913502ca0aa48f542df824e136c16f924d02e13cce1aa925c9e630bcc88e4f2d866e4972795cf2b18920be463b4f2b85ea0bdc62842b1a2ae0ac2745c64b0a6139de0128017018117c637293648bdb3be474580ed1ea908fe199823e826b17b42f8407780ee09d409a4e578b361aaa181c6490f2104d673b83031cae04d437a8cb0826b0c0c5bf8135179602d472b92a70e961cd465892af0c921e4464c4ec38582014c15f4ec189ba0d9c0b84ebf869a195426686ca9a6f0d9c69b4eb9808a48f275bc36725e13a1e0f98e889d0b0d541bf4e7b8c52471273cc54d0a920b0a72bce571cef09dc03b4e7389ca4e92293c5270a3e1a4a738d1390da102ae11680aa9cdf493416d4e57826a0c0c5e58e5719650b5616a86d09c8f1adc90d414b8e8a36620a3c14b028e00b216bc36109ba358416b8170809b013402782c29c530d3432492e0884b17942124da386660e126a8c1bf05cd33f61b993aa91a313741b3912d107633f20bcc2bd0aae0b02080c17902011ed603683c48e130a3c82e42e1857e154c96b42b7817216fc12041638b32186203bc2b700ee058c3848da3069a1b943da833f016a086c4688d5105020a3c17091250f321abc65a4da38e12058c15b834d00ee1b142d98da30f691c260b187088b9320ec6b04163856e0d3403b86fd0d8a1b1c2d984ab0b92368c0b185f91a25368e19f80b504362f669538243a64a090a0b1c5c900ee0adc1a686fd0d8e12bc25586c50b8e16cc3f7813517da0d940b187530302368a0b1c135125224b43a387c702c62f6408282c1086e0a4c6fc841e8b9301dc15b834d0dfa1b1c2558135174e02d495387450e9644b43bf81810b9230fc2f28d128b9301dc15b834d0dfa1b1c36285b3026a) (ReplayFast.packedGroup 6 0x6549d98e7f0d3d01461078005a0aa15bc79c40038d3a40747ea805f00063c040188005010e03cca4940058d3a427c80e8fd5211e11dc02f924280071a7484f901d1faa423c23b805f2102014424d8f5d077e1efc3e087c50e5e0b1c3958087011a000c00281e901b604bc126825305924a3c82a449b80a21a7484091552132427c80e8fd5211e11dc34d90a90b2a126c02a94970fba1f948d4872b2372367404690550ad207a479e90a68937014434e9081213e40747ea908f08ee017c2cf824d23624152126d1b90f8a1cac97e94992035014634e908122aa4264028909f203a3f5484784770d3642a42ca80f11eba46c40519055049a46e485287bd0f8214f43af916f093601542cf94990d2a406c11a803503da069a02ac44b08a648ec02a8f94a03b1a74847869d292a407482a5495841a45aa80ed0810d3a4074a4a52fd806a4bf2a4cc2491b055256a4a81e903da406c30a8d8300fa426412490a508263c02a4ac0632929525e23b849aa92b054c92b8f94a1031a7484094930c12103c85251b98ade46e2a49c6152131524684783cb2101523e85e83cb21b15236082835b066e4d4aa45c4911a0d4a461ad84d925220732a44c7471b3d516e26a945b24c9418e2648464a0b7418c1e5905aa90f12d4283548582b211aa490c4d5124140be84f904503ee3ac2811d02f0796408aa41c3490d8952062649136a8ff1c043c8547d9b3e48740b852fb89aa0cdc27c87f30fea20ec89a926525f61af2a3dc28f207151e637c9288a7d31be49f453f38dea493a9ddc5ef09d6107a2c9c59307f14b3619d816480f301e4966426986ca1bca0fdc1fb04d136f601a8dbca6870cd49dd51cf869e4fca8e1c35f239d1e2634c91c281c3044c9a140ab81c202aa192c78906494aa626e92a8a8ef0d84602546d866a51b2a2bc4d528ae13da598c4e5166151d61ad835706aa303aa39ce9507be3ab2a38c33f02cd38e608c8e38a7770cfc9dd546f93ea277424889d8836306c415e49f5892a125c4fa5025832a4092a36c72902cd0a460888290a8d7135426b84d316ad4aae2aa83baa4ab03549554b9b81aa49525cccb9b173213546ac87f509f151a62728486a08313c48205405896a5012008c01b002202fa5b5d2a716d5519e6178491186d1dde1ac8da2846308c42d841b38c9a06ca162c2c5076906ce0d9855a845714c41158776a8cb511ca24546389aa4662a22c4d52889512674a94491d59518625e84af08d1517e19f81648237046c30086170845517619a9198a8b7506c4204921924213e2a2cc33526a5515e91587f2a8ab13549325445866a51129b6c37326d9514e2038420a8a30c6c18882bea89f0cfca26c4d5288b0d6c8cc411b8c02046aa1bc35b1ba14a1e03c9286a86712e4261841e823750dc380811b230d50c638f8466a80710c4a1553bb86862f3a919c35b2595046e919811aa6cf0f9c85b470982ba1c2243bc5cb1d7d091e216887a823750dc38084f1030e05d40bd80e501d213b40ae94370e0251141a5887709e2184c30b8279236650bc94382470eaa50c4a01811b1bde343c71383e711e9091e27691b301ca037c0c981b1048e50cc8d293672775512e1ce852d0a461a3c2425447a88e42fc1e790daa8930f3474e544787b60f9c8565445a86e1c043098617230e13b407491b304fe4d84a0141cd866e0732a21c5530b9d51062168ad0809b013434a4291888e0a42a1fc3571b4550f619981cca87736643a3874f0fea20e427d87f10dc310b437054378c2e50da943d2870d3e40c2a1cc74d1b3150dea1b86fd069a1ac4278818702ba13b48d9811aa86f02a4278838f0e0550d60a293daa86713b48d99390a86310b42188a62a81b5034523542fa2ea0ecc8c78555058550b62a4854d057d50ae2168acca85310dc1ff54278cd632aaa09c0b71589500e9c89424a5930d6c9405003866a467a6abd2cb17cd33969538b0e858b015c162497199ca124466d4877886e184c1ff471f8956504a379c4d512e1046e0c3817b284a453c9c840a98c2e02a207cc1e7090902a62f28423023609d413c861701521b9437986eb0bca4b24a018d570422082c03f84eb2366032c35984f1030e05d40ac837b26d6024c80182c325f218a48a7832f10ee1c7c07c88928e3f1cc439987350e3e1e0c89a87ab0fee1af427c8957139224cc4d384a5064921de216843110ed500e05486f309e248cc0c353618326065410c52c9823602a437984f1030e05d404b92c8a5a73d4c4dc4b019b322c02801c28f06ea0b9a148c291200548e628a92d2a31b0d641c2411b8de613c408d81868cc70cd433142bb9b06119c15d84648daf004c00880ea8237185c2f2842301521b5c8c681af26aa046c02286f301d248e41a5827ea4731bcc15e83230e7e09fa8c6d23301511b862188ace8daf02a42f280e501d21b8427591b3231a0dec3758175023248cc04a940327b614bc29286d6a4670464a12416da61205b288fd361212940166cc8bcc9dbf278c24b89fc9d1b0cd488f4e818e8e366273ed0d121d60f6c75246e189d648e434f83750dc12cc6919841e95eb2cec5988af48153185c2f280a9084520061ab92ca8ea31d440b847579e4a0b0a122c4d7048a05c2054c6f309e202a40c341af80924d52081cbbb256e2aa2054c6130c1a13ac2f291b30dca1bcc375837b231a)) (q (ReplayFast.packedGroup 6 0xc425c84b1097e37dc01d84651c96113c5c083fd04ca05542438d8d08ee2e2a132cdd71c960c641938d7102c30b041548b74807718546fb80371a4e14e40188f670cfe35c42288b8104ca0ff201bcd270c2a14e4018803b02c237dc68a8063006e3d9c6b8845102b61c3c6eb8e4d03e245ac6dd40378c2a05846fb803b1a2a00dc69385390062392c2278d8f0f661edc3dc91a922de1cac8f994971c9a36348b58dbb1b92375a0dcc5570b0d05862b1803b1a4e14e401881611a1207d46d886030c1e37f46fd855f101246a48f986211c0645ac6c3416182c2158c693803b1a0a183c2c581b904ce37820dcc0310aae3ddc20a8d2a82c3158c30a8d27007614e401881fd03e6342468087fb02c2155c7bb841519e9058668483fd096212fc2328d1b089e3ce465f8cfb22d61a9a01dc031009200ec2ab8f67037205842a0860f049235d420a8d2482c300c429c86151a4e00ec7b382650ac6372c0b081f31b623b5c6fe855f101246a43108d8722d60ef470145418a7200c430a8d27009200ec7b39019053a09943d887b323521edc39d924b0012496a132cdf71ae211440ab8d8d08ee3ce42848f74837711d48ac870e8077349c30a8539007637dc72590810a8211dc7ba81591ae100ee01d8d270a72158c13286211b2600c46f081f31b8645ac3078ed71caa06ec72d42658a721f0c4078de103e6370c3078ed71caa157c72d403b807609942b68d270a72158c31087c3101e12fc25c811f090e1ad419086b3064e0b9c34b85770fda07cc6ef855f0c1e376a3f6cdb1089e3ce22b6c03b02ae15ae6c081f31b09099601d8f951a4e14e4132844f102e380a132c03b1a4e185425c84bf090a12c423286a70ada33440f984751b8900ee6938f950ac614e46c8803b0c421f043f68265089e380c30d856b05a6372a132c5391e7100ee25c8d27097e12c42328f951b22121430a85390d4e183c76b8d2300761f0c407855f04c915b625c84bf090a378c2b68dca9a47185469386a7097212fc24284b108ca183c76b803b0376099672e856d1bf906ee024853900620c64193921504ca055416081bb036a145412490371a4610546a9426586420c9c1758d4d04ca46ba6c8c5631a4e14e4018857b22d6366c3108ed7206e364490a8d4c9b37158c29c87c31aff203c2c14d77849203126aad1a90d6e1ad447b85310af646ec6d84d4f97122e043188b729a4f185c72248f185d207c45bd48179b62372c03788168ff7183c68c458b9bb607f468c403b897e12c423284b9090a39546fd8e3b0ada00ea2c3c0310d6a1ac47b3867f0cb115b6227847519a114e61e3853922ea426229cc53900e212e426184210a7201c430184b9263114e60188049078e0262231c4630a7238441e48e248a730f741e58e0a88c737ac6f783d11be50f9e89c8512877b11d41de4031840a00c2030c061241e35c2125c24b0b9d013635a86b30d1a1a3c23882c9009900c60188213098612e472786170c02107a1edd299193506f62828e24809b47fc8dc4031a2aa0844018804d1a0234246858211037a369468841bd879a01bc901404d83d201341ed858b07b6018c901404d806201346f541618c1e37ea026d15503d20f9c29c80371b6623c440782ef23623842018d1550ada161c231816107b607a402681bd0062352c6e4446382c2118c79241bd837a3f5435885350a6e350c72a8249247106f60f491550ada161c0b0804d07b640ac478404d87b63f546db8d550062349c1248d7f037a370c3fd8809235247cc6e285771b8248540268d4e9aab3754411824b0a6e06f46e1416187b6018c0f481611ac6495c6a5c2ef101e162a0b0c1e907b63f5402b8d9b006635546b68249245e1a546bd8d4b0aee05846bb4dd59b7e14d44114d9b87b6489a6aac031006634922c3c56d0422340410881e91a220f5c819456d8422342c2b68e170c1a38822b6c53503d245547ea855d1b6615b470d85771c32161c404880f22760bbc6cd8d551c220fbc8678d310492028c6ea4587a152161a2b6c8110ad946c61f78dc8a2ab373c8aa82131bad45561088d051b5e01841ed92030b0e376c3068de68b0b14d42c250a987de3842852ce07079e347a84cd0991a2238441e78df2a133426468483d91bd542661e583e51a1542060ab8d8ca03b373c0378dae9b6b36d40378e0a9fab1adc35a8193073215642984f958a7214dc6ff4f039e060f341eb8f069e073c0c1f18f0e840f01d40248207013139fe2aa94808cdf14e41e691d08ad711d42b5866e91e315942c442db86b20cc4141837f05b61e923efc35909ae46623dfc34d099649aa3dec7a70f5a1cbe3a391350f46126e8c891ea811b18dc40d87de80ab01540468ea2877f0b3c4af40db8096056a028c69d00a2036c0258615077e126c87083d521e5126e1ec83eb21b10efe7588eab07a23a8a126d3c903e207ac74140db8d3a185402fc05f21b242d41ee90e0811b42d41f290e080ab015475883cf219101561e583d91d31014634e805100aa185402fc05f21920f24879405f87a2523a02ac0510d3a42d487083dd0c2a523a028c595078e0eda002c8f111e60bcc47740038d3a427c001908f07a2524a001c69d00063a3c00281571fa9001634e908100063a3c8478595213e1a6c85483f500aa0e642b9805100be01d4002405f9e7215bc2b49055214e) (ReplayFast.packedGroup 6 0x11a2004c037041200cc0268e25006e3f5429c80091c4e15cc2ba8030801300cc0268e25006e3f5429c80091c5a15e42bb80319c1636d43878e30801301340198031007a3d9c6b58037100a0a7429c949900fa34d471580390abe202c407873905de043c05b800901fa021c6c481571a1d00f602680330a7200dc7ea8031100a389418c8327058215fc2ae8e0b1e7236240aa83ff22e900ce020803d00c606e40198031006e20140278f67009a3f542ac80570a7201841dd41618cfa1212030c29d06321ac435983270896193c0308b99172501860fe81f319f2342c68081bb0af63472020c03d006200dc40280570a7212e419084b1064e12fc1f981af040e02647e0882700e62e1c90282e70ad605fc6628c81024e2d1201ec033006200dc40280570a7212e425884bf007a0fcc04c8fc1104e01cc9028617198a388423b8d94807b00c401b8fd50a7200f46858e1307e2010201ec0371e4a018c0198031006e20140278f671faa0a7429c844b007a0fc46b88d15037639342bd8dbb03e20182031c033006200dc7ea853902c234140318dd70ae615d41f880411bc640747e0844b0e1d05860198031006e3f542ae80570a720fcc04c8fc11b9e01cc2258f391b09018e6e780371a0a00cc29c806302c2378c387820988963c920b0c031009e3d9c01b8d6700663f5429c8160837300dc21d917482c315ec6d78da103ea352a019c031009e3d9c6b680371ba63f542ae853922ea0fcc1f88d111c6e384401981fd00c647ea027c0371e4a00c401b880506320c9c81c404d885600dc7ea804d006200dc6c18273085645d47ea8321064e0ffc027857b271a46ba027c42b006e45d41ff8f250062201418c8327009e461425c83210d660c9c25f815705ce121c348404f806e3f542ac83990d6a064c6fc857c807b45d401bc0371bd600f4104840f1c2d01066e78321064e15cc2ba8e1b11e236ca01ec03d008200dc6f584151aee34c2020c0370c1e385a01ec03d041238aa01ec03d1bde10541248d34807b37bc0628d3502c21adc3589442806f00dc01e80411a6a130c25c804e808300dc020803d0412058620a8e2a807b092c2fe824b0082103c01e80370062130c25c820902c239246df81f31bb5013e02782490d2a1082020c037008237dc0dc82d91bf5092e01b9432837300dc6f781b9082634ba0dcc031008237dc2a68f76808314e42b181b91aa601043e1880f04121b046fd42098d6e1ac42a9824a837315fc01e8037006206e468481f51b623cf4a1941b9809201c4044404180d2496a01ec037007a01046fd94330bee381a020c037007a37bc29c80310d6201045c485bf08262d9c1248d2e8083010410441619e7a1082026c571286501060188037007a15346f784131eee34ba01ec03d081e05842a68041020a00dc29c80310326013433f86b50d621964330869b053a389471884510375013608286b70d6a12c425f846d1c5e0ef422a88fb0099058601e8041006e14e40b085570372158c2078e2f08aa48420b0c03d006e00c47bb81608373103c7134161881e105469a403d808200dc29c803d1c560994713856324221144712403d8082041401b853900621adc35a81930cfe099c2ab81b9007a0f042288b8111f605821e0c6b70d6a38dc2c7859911ee14c201ec031098612e425884bf0ac611242088e3b007a33fa133c041020a19fc01b85390062099c2bf83f91702114422a8e3e84cf0104082867f006e14e40188411078211545c088fb07f2099c01886b70d6a064c01e85531a7a01362c88530808300c425884bf009a3d9c2328040878300c472a803d1a850ef65c0844f1c490106020804d006e00c47b38e2f0a7238942278b81171a0bf62cc83f884cb18147194041809a103c208804104c90b662fa943284cf15340188f771a81010602980310a9a3ddc01880411a810996208840f006214e41048b81074a0e9c0ac82651a7a33d40318dd90cdd0996018803d1c92208c68c4209806e0fe2026cd6d1ace00dc29c803106321ac419381930cfe01342ab854d02f235e41fc8d4e809b1adc35a84b9097e01342428d7b08ea23fc5c18b9102c3164c298404d809a11dc0b08d5f0ade45ac6b1404d8cfe1adc35a84b9097e0824243916b1ac601348dc8d710f86203c6d2404d8d6e1ad42b98531009a23ec34d844f1af1082647f8b830a6215cc1fc41618d6a1acc23884771abe45ac6b1806f0782482c3e182c9101e1a5c6d285731ae100ee2cc91fc806f14e40188d27006e00ec2b181611ece08243c98449101246a43108d5f04ca35ec8b591bb1ac509962b183bc841305842ab86b51a4e00c47b3803b0ac600dc29c86b7097212fc0c98d691b9609942438d8700da11dc310820911fe1f046d88531058e15ec91682d31c0509960b085571a4e00c47b381930a72185401b8d6902ae0ff4684806324ae1c948d48d5523e6380a0b0c03b0ac600dc69386150a7200c435a84b10d621acc25f819308ca3e541328dff0b12202440691a90f2e18846c3816108a635a40aa83fd1a12353c8f992d9053a380c2388dcb1aaa0bf428a919a82c337fc25f84b108ca14e40188319064e2e041fe81551ad205846e54265807600dc69382d90ac614e4132844f08a2346c6bc81550f26364c40491a90c41099601d80370a72158c8b9849e807700dc69386150a72))) (q (q (ReplayFast.packedGroup 6 0x43340ab8159041e3f6c7cd92eb20b511461cc9490809f010c24a8471009e0fc451281a9037b015c51540558732015485783e9215501561eb83d12171010e0208399037a1154021821700a9084626581a789be141a034c1571fcd010e0de8041042e11540de80410732010c1e6806904224082034c069046a118c1cc845500860f348608019004e08ec0618f0280d311541cc849f00860f347af80690ac601040de81e908a24084249873d0eba46a41e2845507320f340de804108e2069c863847b02ae3f62249c399007e124a0d3c1e90732069c1059058834f1d7489d80690ac6148c2968399039e484c12d82c921861a5c36a90c880870e642318455037a07a402083c7003242fc87d853f042248f484d903d20d2010c2b784b9034e1d7489d901f02ae3fb225cc019004e08d411d80c31e35127e30b8463037a0e6424f90c908aa0f3478d841521f5127e020827923dd124e0ac8f9888c7181c30590ff073211541e690c888ab01040de84550416417a22ac451204e06f40209085042e436c0ab81591fbe3e74922913d234d11460de8211008106f600c8021078e0264020405580aa42dc1e690ea80ab0f4c1e490be808301041cc81bd089a184402a444da88e0f641f783e5215d06f602084510c2206f42264451873201520dec399037a113e1e583d71d2d06a63238448808301040d4444d87325122224c399073a4fb21f8c9f5141e124c4fd4265873a478a0f3c4eb089106f674881af87c63a7a030c39b073a01820d4c39903523a5474e83c91d4906a61cc81e7073242dc1e790d080bf13848d9405781da015c027c04f073206bc02f81a90856141422683cb1c3906be027839908c610ac28281bd0796388202fc39b07320e74132805f00c3140427e84c6809f0e6c1cc839d009e10ac02f850309fe118c0d484c680af0e6402b8061035e0fc4076844f07ba01041f48217215d113e020839921560f8c10b90d287e303b4020839907a20f2c1eb821721710106020839907e106be0d780ed089e0f7c1e483e100c23a7410b90da889f06bc030805701da43441e783cd1d4a085c87541af8732015c85b8399215a018407683d307aa0e6474a8217217d018607683c70042006404c805701da0e6403081af07e30fc474883d11d250fc61ee83cb1d3506be75281af07923a720d7c3991d29018602b80ed073206bc03087f5008213ec0f3c3e107aa42b2020c3e5008106be0768903010a2242030c0ed073208241f88041216d015e0308057035e289202bc05700c227ec1a1839911220564995846a835f079c6cf874f107247ac31487451076015c03089fb01da0e640d7846b00aa12ac0a99205141e1bac308870114621a9c4e084d91e99079e02b806113f60d0c0f3862923d620dc3a685431121079e082839908d5018602b842b0d7200641cc802701820184267888127ca02dc3a3844f1a5e34b43fa914b09a213e2030c019004e03042158061089e03b41a183f10a861fd427d84f9092a13540f3444f885603b43a3874f0fea20e427d8d0d07c60f2c20a8f110c223c4a030c42b01da01843fa84fb09f2125425184d503ce0ff61de93e483cf225c44492a1114501861cc80608373063c0c8877880af10ac0768057092e13ec3fa81b908961ae41cc84cf03ce061c0ae84ed1be6452a0f3c0ed078e1ae49ee943b04f6217a0dcc3a101db06e403e804d13f6015e8a98266809b013403e81e701da006401380c107fa113c02b8881016e10ec2818f18889f140428190f287fb079c07683fd00ae06f422684e12295113671185051c8106f60de8e4487fb0064013804d018201f40768881016e10ec6998f191a6a13fc8a5407d80fa06e4448804d073228949f285990e9e0ff441c91eb0c5252120d7c399073a06ba224c39d25d906e60f381b90fea0fc63a391351b2e105468641b981da013427c84d109ae134c26a83c1037206ee1cd8437037506e60dc8a20878310dc01d41e7809a10dc0f343bd816e441a172c39905b3167c04b83fc83cf079c01d804c83cf03b40278a2503ce02dc44b41e79b2e1d2c3a387cb0fea13e42518416809f079c2828501009d079e1cc90bd1bde37b413240ed809a10ac1cc83f90b32079c076424b86b60e0a0f3c8970032009c0608399016e079c7858d2d09fe092a076c42b07320fe42cc80ed1449099e448807712f9092e1cc8f0b1a5e092a132c4ff0497140c8a541b9a586512c0a788e681db10ac1cc83f90b3210c444b40618e8e44d48bf8d9e809b03b44f0887b086203b44f0804d09f613e403084d109ae134c4ec88c513ba018e09f9204809b03b41cc87f30fea1d1c89a804d1b3e365c8f58d0d020a18a423589d9037211346f9806284130d0c3a39135040f4ea46cb41af835e11920f3c411081e1d820ddc5e5083d06e63a391351b3e11548f5407d87320e74264807d035f4ccc23340ed90f60d0c00c8399004e02dc2a180c10e9e20e48f5862900fa27644f386ff1e16015c78f407d87320e74831406388961ae435683991be2133c8a584d1081a1e72030c44b009a51bc3fa84f909a2135c961813f1189015e22784512661013e1cc8e051c0e13f48a5404da26a1d1c1cc91eb1b3e18a4082845308d62762020c39907d60f64855403d8c3e079c17286930d2e1a648b24037813a03b46dc40338caa51ea018c467247e) (ReplayFast.packedGroup 6 0x38cc2138e4f07d2391202fce071cb210546a440579cb238cc2098d48809b0d647464041a30244bc890403b8d621bf4017832c80570c8c18a82bc804f067412040218042009c78a840f1e0d009e2098415216d00868768f1d0822430200cc04d01da06ec00c80570082279a00cc05700be009c1ad8021003214a4291851b073614b421b93d10846107ca1980cb0976023c03e8eb7225644b401587a5007624c41c28f7b0662260a03ec0570042236a02bc04d01da008432c807d0fe6015c17e84f880af01f43f98041009a03b4010865900ae13dc27c89eb03521cdca37407d8082017c013835b009a03b40108659225a20eca2a866500fa444c08f848b066a0f044ee8479233d01f641d807d00be01340768265004d01f602680ed0042015c47081a91196017c01386590926233c3fa8d3b0e8e22f488a8f55020a153445b403ba87a017a013c02111ce013401d8027009a03b402f8019073613949e88545085100ee02f802111ce0d6402680ed0cb20e72010c02103b6017c02b803b049213c43c983991486083c3cb821500fa262417c890a807700ec02b81db0892286a01dc24909e21e4c020805f00ae13b4269824703b6083c4f581e705ca262448582f90e5600ec3d6842b2835076e124815d0d6213340ed44ed948606a451e439d80be0cd400c8399073a4d4c8cc8105085650c203ec1a905ca01f2124c05f030603b43d984490492009c1ad87b909da124c3fe8721270d1ee60c187b30892009c076805f1a2e1ff439087b786b64e1a013c0ed1442282c24880ed004e4574683402780be0cd401381668f67060c3c947af85f21eba3d8c7d10f91017e123805e85370d6c26a829a8f2f345c8ca872a8f2706ec076475da2ba345a39ec4e30db11cde00c839b08564f42395c3350495091e13d82468e1f135422a466f8dd2464a126c6f9100d091e0c0824708560134076824d10be215c26b867e849b093433746e79e6e1fd2337c04d01da091c215827d03021b9c45680b5254e1d2c21b8735255e2312126c181048e10ac02680ed049a06ec337424d848e10ac02680ed09ae13e43fa87470fe644b4890827704991b9e45386e709ae4ac2373d2a711d519be49d88e709ae4aca310c1fd03f23a0a301c7010a03166435444ed9402124450a424d90c64a9c48a424989aa134c5104247803214a4291851b073614b420f842309da09dc04740898e321afa015c9a5147a19ac50a4027816e228a00cc0190043013407640198ba200640108027005613546e884f905fe19ba015d43710e5009e01080190ba21882010c4310c06008401d8896804310c41234019837600844e986030032009c300827b114624ec061843101723c62010c6010376008421888a280431c3c0dd84f90ffa1c843fa87470c0600ac01080190732009c2fc85fd070e43e4373850104e609e41248911204a0224126470f8376180c1cd839d09a2135c26988e7144210840ba84868dcf366449d462183021882360c35707091a561a692688cff4ac46cc466f9f621fd232cc4d509ae239a310c4d51ba213e417f83670fea3ec442b429b866e467a119c23305351846371858c8b270cd43ef41bb83761bac27585928c1718a4133407d808201f44f546078f961fda2a2c0cb085615122c9d29500420e6c01385928bef46541c145f39d021fd20ddc20f0dca06ec1be84f12445164e2f284290ec603aa0ddc4eb0bca06ec68980411365162e0f78f648b0f0d8c678456da25a2e6a2aec3731ca511261ce853e84cf0d3c2e586c4837b0d3c8d640ed944a099c0de80ed0c8e27ec02089e105ca240c2ae833b1eaa27043a3856d05f23ad21f8cf550fa6116a076c1bd01da11244fd40ed837a1bd419d80ed02ca1d1c3d387490fa215744e0856d0896161c17c82f30f22240c4cf89e10b364d2450783f1087a0e8422c45878aba0dfc4e0456d86ae0d6c1ac89531462340c46a456b86b24d4a2afc171243a3d522a6c28f0a99157613b89530aba25f419d80ed04fa09ec4818891125a38d405a92748abb0a7413345598dfa1fba2a9c34524bd1536324834d058114e614783751b5503b6020853901da28aa29cc1050a7227ec08682668a830cf439b92608a7f13a4a10453987320e7426684668a0342f420a8f1889ff0da417344fda2ba13ea261c35b0de512e617c8386892713dc24984f8893f0bdc7424493a8de0bf61cc842b05f9118e1ba93bc88ab10c427c4265907613541324451823e444a0f3c9cd08a2281c51b84911436079c52184d51ffa26ac02089eb05ca242c17b83351d0a1e9441d8265a4ca19941324451873228dc10ac64f1f59017e02089b30732271c2cc805d886e0fe2026c04d00ba166402f84cb041f015c51b405f809a10ec02e84e100be17ec28340618996138c373850680bb0e64026843507f10136020804d030a26ca026c04100ba083c03086b1009a27aa107c5050032009c43d80c1016e351202ec39b09c21084065805f0082008401383350306231407585f313de137489940558cc21aaa027c2831065010e26f848680830104021804f00ba184c02a405d8c2e0102027c04307ba0f8c1e580410c26185c869404180820f1c01080190132010c027845103d2010c020839908aa42d41f1815702b2439c7f28fa3042a083c811905b054a017416787e088ab07a41cc83cb07ae)) (q (ReplayFast.packedGroup 6 0x23ac26c8a3310a20d6c19a81890306235c900933f1b9a49742b0946d0f4a047c092853d225a20ec44481731ac24a0c4bf809d0cd2199c2d183e691d728cc0ca819905da0ba408f831106e6224446b897f275605c2473ca39146628444d0866b25212386271929a91b70cdc79948d589ae4cfa444c1950332064c9ed83111111233e248919e91971c840e648c586ea0ba2453c15d114d04ae1b981950332053c09548b986b20d5445c48bd9b3e0414a4048b789aa1b42456cf6f1fe20aac7dc48a78d660dec8a748a38ec624da44bc11f09fd22460cc819311130af408c933a910b06640c99335057d21ee519887b12fd220617a901a90f718c44fe43bf832a064c0f28eef1df23b6476682a5077d0db61b68349229d21ce4d388031235218e0ca8199236d00160028029002e047442fc4c910671bfc404472385e60e1a19ed4890f4d00160c2885f101a00144e4889b030623741ac8fbc85b7074c0ad40c1a26a1d1c19e887a800b217c406851d002e14bc01286ff000a21bc27087230182132405b8661136a18c40868ed2800b1bfc356885f032600140c188531102227c27184ed252a21ac430828305e60b6c419811f024e21f43ef8884800b1bfc42f81931102218c1ac800490c71bfc43984e309da4a54431835506ae24fa440c33d039a1e9c3a3913510f73d147ad48738306238a431c6ff067a13b49f287470f4e0dfc1798183117100169f286ff10be0cf4406851d0a5e1d1c3d381cd06fe0be427084390a0e132433086ab0b360014276890c90bf20344338985030a060c4b2833527ca4c8445948578bca2d0227fc195033213fa418cd611315209e1ac835b11c50bc60ca819906e6053c34082f09047273c17989ac902f0bd417c898e901b1bdc405c4cb101310e49234805a5a6263a237c14508dd1fee26d819503323d4c0b88b5912bd1fe632391368fdb379c8a747e191ba0ddc4ab47df89ce4e9210cc1950326167410c47d3854a1f848d347c991c6444c51642df85e60b7a3dcc5c10f721b7c25584b722c20c542d847b986220c748b084af0b611c4e17787128d0f1a1c29d47b385e64faa3c9c655200d1db603b8aca8ecf113c7484751842a45d467547378d5a1e2a38cc417094e1162364c4310fbd1a0e1ac85bf0b1119667398423023e17448f245ef8a92458a2f5c1fb0db91776343868303cd170e26b8b9a8b3f02d45ec4589866e4a122c2c4d50e32498222dc491087a13d48fb845a8ac30cd49c2872a8a9b0414a4445458b3e460a29dc4e70db114c621a924687e304341f8452d8bde17ac0f34529812a024401645238d8e12ac25986dd229e0b9228dd1d723c507ee2bb91610b5207ea276c67b1a71131607a911702cd12c64168837225a1d340b983279b3e20c46cb4319864e1ac418c8009057a1982115c4d70ea213d200cc0190455124e00c939088cb006492c446180323a2a0a3c019028d112600c8fb6878300649ca4135803204d2127c019049d0e7600c91a4873700646fc439980324f521b5c01906d5039e00c80e68703006497c432980324b92190c01906510bf600c846085df00648c542e580321312168c0190b85099600c85dc8493006470a41498032052208bc019022d091e00c92bc841f006495d41fb80321b220f3c0190a6100b600c802c83b7139c33c86d88113135404441bb80960ed20d4c629259105562b2925081db333c62f91531981031e8a98b3e80af015c30b86012865017e8d5838080b74edc3d3405780b6393c02b8d1f001236a40fd8e2080b7379c0048da900ae347c18c83271c8a016c02f8e5f057e1a941538c5b07b2388202fc01900b6398402b8d1f1bce39140048da903ee00d435b86b50a92017c29885751c424b446e3405f80b6398402b8d1f1bce391402f80091b5206546e382d10ece264c15283e51afa443c703405b8032017c6f380091b521adc35a8319064e15cc02d85950d3601442988e5f057e0a9c4b4405f9c42006402f81950d6e1ad40768e4f0aea14c410680c681db00246d4805703f6347a02fc2c91bce00246d480571a3e07dc6e38e212426017c3b640c79bce00246d480571a3e07dc18c83270a92152ca168e5f214a0a9c5b9405f85de36f4722405b8d6a1acc9e240579bce00246d4805701da017c0dd8dc700b6085c72785651c8a0f8c70392e91cb205542c2405b8376371c02f8de7018e016c0398e211b2a15bc3fc876d0f860f1423b8e44818f017c6f380091b520c6419380c7035202620ddc05f1bce00246d48319064e3ae4105923d035335240238d7d057a0a9405b8a5e80bf015c6f3800900be36a2076c0571bce00246d480ed00bf07a49e781eb1b8e3ae403a86091f66017a076cde7001236a418c832701da371c105923d008e35f415e904281db015c07686151c9d03b60dd8de680fb145434640579bce002403e80ed279e393c02b8e610ac206a202bc0191c661adc35a81bb1b8e065475c857b0a62352402b85510822381a0ddc0091b5214ec2b2858902ab202c404875f2276469c9228d7d02aa36520d4c0091b5214ec2c4880b0ebe469c0ac8d7c81db006403e8de7001236a435b86b5063212c43588327097e085c0768dc703d623d40d48e610ae614c42a4942d0a96397c2328d4e83530c84193866505d22dea076ceb90c12015a03ece3300fa381c1ee8e4480fb) (q (ReplayFast.packedGroup 6 0x1e9c31482db0e8e00a488a81050a9a24ba031c06312360d0c35c856d057a00a43d7883880c71ae40c9812500c5071e0e3898f1372250c26989c30ac222fc43181730cca19ec3ac89cf10821b3a0e3c1c504f624ba0e2c1c51226246c2b088631152199433d912b126d07161388195033224fc1b4856105d222bc332867b2256256a0e1c123015a0c240c4825704aa070c0e2800f0e2a1cec0e3826f053609ec4dc429b84de02b413d829a857b06248f5856d05b6257a14dc4d306120a6c45f81730ea61d1c89a8d9f020a062415e896523d60b6e317862d0a250af60cc819306960af214dc561131d09be48d891d06d206540cc892f0ac213fc17488a9023e19ec8f28936838f0d0c0c493530b124a0429e85130c5a18ac08740ad86120d0c1cb8845015a1e9413d83851095048e1848189038e07041cb8847108a02b43d2812104e2212a090c34301830bdc1c140ad8d5a0e5442784d30f39018e0ca846f032a0664031867b1189018e2b0802901d60cd44138063070a238ca358827066a064c3d287a70f5a44b43a391350f461f240b991151eb213e408f80cb020a10ac16d406380521584413884328d61ab419a8195032e06640c994550da219949c387a50f4e44b43a391351e8a44546cb8f592732343415180ad0f3208e417482ed10c603047fd8311023e1cfc12b911315f500a6014844b01d625e44c2897f04de018c3f987f5225a1d1c89a91152732041431482f112e6134c42481890ac222cc1ac817322260194091832680c709bc225812100c618a414d93988243065408291150ac21d1423788b3225a20ec4b9835922261fec683847906ea20c2031c26f0d5a0cd403181670e8a1d3c896883905e234344b984d31a0e13e42b088b32226102c239879c80c709bc19a80630e8a1d3c896883902420bc6178843f226e1a0445984ab08a21222031c26f08960cd414d80631a190a6e4248195031220b4896856108de22cc4b9835909ae05cc8898065024612c2137c33512be0d541c285890f4e1eb43a391350f46365c031c063024304844b9412b892a341a090c4d3275213e2031d21b0956018c4598413282900a6090851d0a5e198419a819507ce00a450189851eaa1d1c3d387f52916285c095838305e611bc4d340298052005c08e826f12da0cd432d88b30ac2257c1aa93530cb622cc2b0895f06aa0cd414d925d0706114c3de879709a6262c4b9870b8cf21a3609f848a8537196c459856112be0d5419a82f711de0e143d687a32502522c229829b12e6262c09f8679264a056a32dc33506b2135c3de838484df00a400b811d04dd15860ca8199104109be8a981950332196c47c826f1e8a0bcc3a987f5132a11bc41089f1118e341c24a911326022752137d1530cb623e419a81950332158413792011d0a231c410899484df454c42686ad066a06540c481990f4a1e9c3a39135222a365c9cc8d0d0216041c317862d05461a34410887d132a4a9c0578355124a1e642d2826f0396252232dc2f90ac2196c90b91148cb70be48a9884d0d5a0cd40ca81890332064c08581070cb6405c15183870f4a1e9c3a391351b2e3434346882110fa265495380af06aa1e642d281c68d1b44b44268189118e0d6426b88d502e61e640358255013a08e47b9465b85f20aac8a193988ac306540c98ffb1e96414a0e3c1c1038e1c2a1f3c0eb144e25e48a989f682570d641ad835511ba28fc09589a6824328cc4bf915313f903ae09080eb07ce28cc46b851d0a5e196c19a838525021e9c43d874711790f9e0908a33032a03ac0908891062250d40c188b90326049619a838507ce4a02090c183032a03ac002846f0dfe39dc09292a11172064c090868d1112269c17b85608d1b26b417b868c8243239c51f88e3113e048448648e7866a064c357888911ba269c499889b120e4a9c13a87470e9a255c3d380d5064904960ca81970332064c13c834b057a09440ac86090d521d5433c890d1112241a075c0eb024a1bc4292852f23be4a5c9a748d786b2060c46b456d869622122a6c19903264922075c12511c2007c012818301d61bb442b43e78c521e9c2a682c2824b0f9c0928335032a06642b68a1d113e239c0c1882711c6136c2a18745225a456c0b891d512b504862cd827926c224dc03f8275024203544ad48e78a4a14bc34b89ad05ee243437f92a48adb04942b68005032622269648629291a0b0a428c7a7039915b60028335032a066450b8a3f09b20d6c0c188dd10a215b4444831106960b9c499811f02e21d4c3a392a71135222600283350332064c15e810502ca17262e487448adb28fc50b93bf134d0f9e09280050332064c0c188270ada0f9c50e88e309b6239c444811f02e251f43a981050e8e0af444f834b254e24da473c193000a15b41f38a1d0306238c26d8827033226b4093868d28fa0d2c9e34889832600141f3819503324f6c8e5831112b60af40828d9f0e8a44b48ad889e8adb060c4138005066a285c51f88dd09b24cfc08f856d024e269a2b6c193032a06649ed91cb0622255c15e810502ca1d142b6889a90a313640ca81990326199433589a705da0ba408f831102e20af43a98105263d0f9e1ad833507cd1a364d6893725ea227a2b0cd6512650f9e92e8e7b0ac108de3d287a70f321d1c11b9470824b1494297868d11ce28e41ad8a1109b2) (ReplayFast.packedGroup 6 0x4dec00f889b10c20cdc8c087a70f5a1d1c89a87a301d6223426a8123840e13e205fc4c90876141a01dc01f0a56149428e81950a5e048c0478125071e0e2c1c681890332226c42d885310c21ab41a08363017e0af401d914f113e371c165825b10d6225c8f240bf8d5a216c00b8193004a369c6f280bf1a8a221411d8866833304941c6838b071e005c01281990392453c05f91c11a8907260ca8dc7053e379c0f5827d11d90666091852f0a3a14ac292808f024a0e3c1c5838d0312007c06a88dd251a22a20c4cd5b1aba453a092c123003e14bc28e852b0a4a023c00b8025030e02fc07588bf10de24744a180d5254e02d476287450de244b489089ce8247048c092815d003e005c012889b139224cc1c7838b071a453c05f80b51a9104960918181246e2472091c01f06fa507c13f8125024606240cc81c90ec6227a0e4c01f03120494a0f837d04fe048c0cc912511450626092812306fa09fc00f941f12ae1d8c0e1895b070a13540c487a50ba248aa0ccc357070a1e9441d84d50da217440c481c9113506262c4944d0b6610ac30c859b0b3a224c21989e2824b007c075888d129e4494494412389e2007c0918125071e1bac00f8189283e066444d8a3f039310c4a264199803e0e3c0c4941f0dd6070c1c287a7226a06643f8885a8333007c1c78189283e1bac0e183850f4e44d421887f1289a24da0c4c86f139224749468942824b0e3c00f870301523b840928351114d049600f8853117e237440188a8824714ac292851d0a5e2234513894f251a4b3a01dc38f07160e343f6401f8246224c00f838b02460494446886f06a606540c3833506ee0dcc0bd837b10c221ac44f826f0d5e13544338199070e0a0c73887a50f32096412b8f42803f00ec13a827d024609e442d81c90d62005c0cb801f004a06641a6846525de1bec0c4419990de06540cc886705e621ac44988210bd50726091886f249a218201dc12300760494449403b8c5a048c42c8197033207241c5803a839318b435892ef229e07240c3462d8246216400b8193004a0e341a7834d10de216c05f886705f2067405e8edc83930ddc0e4827e8bef09dc42f935e80a7360c029846a82c310fc27281608bd700140c3459386ce0d7c649456d8dee1daa2b0c0fd00ca1c1204ec065013a20a2041c0fd010501c6038821711f9153633a829705d5110626686470dea4fcc2e385c10d8e1a84189858f0882079a2a3c5951ead144e35280510d5513fe2a485470d8513b6065811f1ce512ce3408f828963193c3c8875088c31bac97b867b0bb2177c23086a483a301ac0e843198d6a0c62244c15d228900f62bd803c889f0f6422741d78012075a137c34d04dd069e26481a688e71324298446f8dca1ee2228c4cd0ff100ce1a6803286430c7419043e78dda13b214fc0091b5108ee11d829e85430cfc15042cb84b60b2a0e5c18d03950efe358937c864b1eb41924307860e35420e8c1f303a10b168bc82c480330e6c00c43018602457a1b5c3411c110cae1ba836a86430cac19042fd8dd60bf21b6c4e70bba1b72196c34906de0cb21a3c43f28d10cb637485eb0cdd0c3e37181aa86130dbc37792a285e317dc27b42bd832e0664359836f06590a6e35893ac84df06640c9927e84ab0cd41ac84d70b260e14077913084330cd49b740ad816e02b2091c12303930d3c0cb81930b9639dc1284123802e009405f8122838f135495941238d6207240e3838f0692048c1c5914f09664a243078277274e33ca0eac6e5269d071e10c81d509de0dec0e381c926c21b942fe86de843307140c341d5838e07540e48199032602dc12a834d057e19549b08649043218542188edf1e29095613a8255067e10c412a826f139e25944a192a710321abc1b2821b0e9a032c187828326da263a137c1950332070ca31898b1aca20844114255923a08960e1937a838f07540e481c50d6209fc0c3815d06ee17c48a7834d038d08861ad9314838f02dc21881c7032a06640c988210eaa088430a8ef8838f23cc0e3835b121907560e28077125225e405c8225137a06540cc818704aa24040ea8d6505e620844cd41d583320d541ab899b03aa253a12acd990e961dfc19c819d05f208f41848d64844b07140cb819906920e2c13e803b120107260ac822500fe07140e480b704aa03ec218842f012e277a12ac7330e8e0954953891684ab4e24399422580fe07140ac81c9016e089448088ef067610c4776422582b207240ab86b1044a0e3c1a4838b005e453a112c195003e06640c9827f239608847758edd03de3bf4304861511fa3bfc1df840f1ded088640b896505ee257a0e4c199032649020e3c90111e623a4486833328c5071637d880a83870d6c1ab895a8313132c8b0860f248d04963df800482470574358836c815b170c06a871c81431244122409f81d6289a033c34326a60aac94040638612018c110809f0142019c05682c90686059c3a2912d1076048c48e89b91286201445f8d3b044e273a091c123024a09c44a54125868e20ec89691c304e222bc4538d3b12b5048e13b8912815b0d0c05681670e8a44b40e2898f1372134c0b98561117d02b64e1892f04e22552033c6b903260494a36406386121ae40c48193024602b40e1870d044a1c440e48067038e018c12a8125824a0be4014425586861ae40c4838324ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef426886ad072e0e5428e84dd08750ef64f483bd11390eb60c180e70a36110425d86af01ce0e5c1ca83350a3a13743ce8745105a44549b88453075a1af444e44418882039c25dc9d7077a21fa220c51b09760e5c35783950a4a13743ce87450dfe4dc41cb83910d5e0e543ce87cd08ae18a43a280e71eaa3664434844110b91496073851d8a3a230a25dc0e7097514761de88548a37039c268c9ed077a228225dc9e5112a0ef621783bc892721a449e80d51169110616290c8880f1a0445d40e7880e039c0c1839b11bd101e22084070bce11040738493080e039c0c1937111c21d1c9cd88b08927060c472447d851e33f21d7d469244239cc22284470bf64cbc10383af0391112625694688883039c0c18854880f0614073818311810ef61c88395077a4dc21dfc66500090eb61cb83950f3a1d149148d9910b9039e073839b89961bec298433d8f3e105a135c397072a12a43ad817082db137436940e781ce05b419e846504d50cf613584dd067a4ebc450433d84d60d64378833d08e64dec43f433d866e4a041c28453067909ae1358185075a27441cd84350a62179438f439b830a0e6c1d6c6ad072e0e5426e879d0e8a20b46cf845323d509ae220826b08e606141cdc6f113a109ae26e844882db061444e93af1395039e073839b01ce4ebc44e4139872e0e54254875b0e9e05cc077816681cf0efc1c8839302da132427080e7092638449028e0d215a3fe40a18139075a101c016416d877e05b41358185137509ae21a839321c206144e286ed097627420b6c43507220e4c23e9153092642b487084bb09a2032c0b6848b24423f7c36a8a3b1ffa09ac4d79085059e417a0b6c3590686047c0b644d18a3639cc2118f25028a054c36a87890586263225dc397072a137432c873701961d4c75b449386b24dec443447d872611f428190e088fb14c443f847d09ba1bc4504447d8d5a0e5c1ca84a90e9e4dc2232c359066e1ab4230c397072a41d425440e781ce11263568397072a061443884a90e9e4f92073c16b07220e4c26884dd086a11cc0c289bb13a210fc8f19205215a1b540a18139075a108c07391d2888306144db443b919612a21e0c0cb0cb10efe1df84db07820e5c1c983951c1e1e2a1e0c18509b60e5c1c987530f4e1f5c7a9847f08fa047c33283c1135221b44c88b9b128247a40e689ae87831d4c1f38185072e0e541e08a41113a272c3578eb7173612a44ac874f086a402c94e92ff130e242407782f921210f061cb83950d5a12a43cd874f106e4bcc1e08de902b50f061c8839307ea42b21dfc4db072e0e5451a86ad09521d3c9f28894873b0e5c1c9812708fe1f6c3ad8f52873706144e5439989d248120e1c4eb272d05e61478179024a40c20bfc1c302fd0e1e03b8ae680bf0d6c357821b0666017a0f8d0a11d6607c4839438199ae33b48a98c6a86db1c3c1a9d15d24f90cb61ca83970f150cae6338cd30c6233a2194c4d509ae2d4217ec4f909aa135c5b042ef88f211d47e542e58eda3162168c33728990b2e7e58fd308ea3f32002c00508810af6002832c854700141b6429f800a1182137c0050e250996002852884af00142964251800a17720fdc00503f500660028018849f00143114249800a124a0a3c005028d091e0028448847700141e04135800a04d2112c005049d083e002839c840f00141cd41eb800a0e620f3c0050655039e00280e6839300141c041c3800a0ca20ccc00505f9065e00282ee832b00141df4193800a0b920c4c00505a105260028264824b00141244117800a0522085c005022d041e002824681d7001410740cd800a079a016c0050059020e229803f0105030e198944c813f02a43b1409d863e12ec36f408f85f23592033c0bd264e3662031c0fd0072027201dd0350d2900960f59072803f428482a81ef2035005e1a087f10b7e45f2002c00504ee09cc01d891d04ea23cc4378063003e14ac28e8195002e064c01285cf018616fc05c8ee71e4e3bcc30981ef1e4100ee01d800500ce018c139801f066e17a404f8827070a1e9c89a87a5032a065c04780eb25e20dc4066887281d7200c49b40cd907644b42f4809f104e0cdc35682531d6e358494182d7019a159c3cc85a70bae204c4018774813f06540cb837727bd023e3f888a880cf001401d806304e6227c42d81cd0f4e44d43f8403b800a09dc470803a80c7001400f806322ca1bac5194063803e28fc0028277003e272404f800504ee007c4e4835b04e624cc6d187a5107606540cb84d50da2174403192f104da03a446e4063800a09dc00f89c904e6507c44d82530d921f8201dc18701d206540cb837927c100a61a18eec800b001401d827b0052018c1bd939d1385018e01d827904f600a4479894310de001429585250a3a14bc0c9808f117e035403181c1131e0dd40c384e10de21b7c7a085fd0b15018e13d81951ea21bc40c34029800a00ec13c827b046a007c0758187114e0d2c014889b2702255a014c02901d6061c1bd8335032a064c356812510c22164446835723024a042c4935300ce224c3d2810b0546041c37592a30f3240242d28062824b00a407581870ec61bac48282f926ed001601d827b000a273c112889e800b00ec092827b003e27241a1886f032e064c73b8543016e1d1c3b087f50b661c3c12889bd069600144e141258386) (ReplayFast.packedGroup 6 0xaf4371833b06050af620385dd032907561ce81951426101c51d84d7072e0e5422084a903aa0c2c18d836f06ea27144d182bd05e634fc4c04441873a284c2038a3b0eb63d4c4d1837503ab101c0ea8a3a861f191c26686e3061e493c188832f02ca041423584690aa212d436e86df0b52064a1cec16b021d0c1637a93e9080e2744185864703561fbc87b834f131a243c0478938821f4fa40738186800f0654203852d0926001c22581950a5a0c1426b84f706161fcc3ea86b9080e14441cb850f0a160e4c1ce93ff0cda207c40d8633021e28ec220919f1389043e3238e3c800f0654296830509ae13dc3fa874702ca1f3c3f987d50d72101c28883970a1e0e4c268839d27fe19b440f87391036001c7aa8a0913fe18444cb40078a220e440068007072e142c087863508ad13462038493943e284c3718e4288831ba47214407832a0e5c1ca86af09aa3ca420384930882284c1cb8395032a4afc41f84931ac219943a98ec1023e4a0c26a87f509f23adc06585d10c5d124e2688195072e0e5495f87f503021c3c42a4465a5063adc7608d610ba213aa203c5ab09a2065426a8397072a4afc3fa84f90d5e3ca40c08465080e19641b3813910f2125c43f440789a2060424985ab072e0e540ca92bf107e1abc26a8f290cca358436785a506c2101a249c60309a11196268846503021be40ca8397072a135495f8753107e0bfc19d833f0d9e19943528649116a246475b8271092511961ca8397032a1354357879b106e119468685ab257e1fd427c842b107e189c50282ff2916188c50c44658b5613440ca84d5072e0e5495f86af1e521e6c41b883f0cc218a48f584650c4e281417f84970d9e162c4f444658b6613440ca84d5072e0e5495f87f509f211943a78181049a1c3c216841310aa059c1b3833b0b1a25aa330c5b309a2198437c94828cc316ac2688195072e0e5435784d50f3620dc232874f257e1fd4380947f0a26275c4f48343093516ae268819509aa0e5c1ca92bf0fea13e4357879b106e11943a793e90b56059c9d486278cc2237c1b386268cc306042684627832a13541cb8395257e1fd427c86af027222722d5c4d127d206541cb839509aa4afc41f82ff06760d0c36789870cca193c38086a48b1b13441cb8395032a4afc41f84d50d9e162e33286028a47163c08344eb8196047c332862c89a3065426a8397072a4afc3fa84f90b1606541cb8395257e1e9c3db4483832a134c26a8a1e88cb06541cb83950d5e13542544461872a0e5c3ce874508c21fbc2288967020a4b32230c9b71eaa11644b34379832a16344c889a906124fa41f88999132e25842488378852f0a5c96e4459a7ce201c3248107083319f435243f18d6238a4403834d0c9212b425585c70b82148c0c9831b0c4e1b642ef81068607065418189f312de1254324879113ad0c0e0ca8491092e25d418189da86f33d5408687490fa2116218fc1951412287c2488379063e24e21bcc39704ce4e4c31483f113190c7e1c88395017a36643a587490f961f4420c84590b660434403898c84af19f433980cc841f10fc6b941e7840e083a0cac0e7032a28bc0f389bf063e137426c88d3141a4d8c12b888e863f039c0f389bf066a0654517835b0d5e118216fc397072a13420f3c0e7111e0e541cb80e7032a28bc35781e70f3a1d1403b927d12f5079e0738195145e1374337419581ce288c073846514521b8c330831f01ce119451486e3032a283416f88d303ce27e49fe897b0c921a9218fc0e7032a283416f88d309b60e5c1c986650cf6120c4ce42df81ce11949188a2884af4e044a841e781ce119451484cd03ce095a15ec3352681095e37293f1269d089618a926e83cf039c2328a2909d60af44df86510caa25ec31f825709d6039c0ca8a0d08ca28a437292310db2079c469866505bd0656073846514521b9433c84e701ce1b7429d831b06220dbc1bc89bf12a20654073846514521b1c25686270d8a039c2328a290b66019c49585cd04ad0656073819513f219e427386dd06de26fc8ce899d0a76119451486290f6608944bd419581ce19e427386dd063e119451486b3087e13348e384c6813b1acc36f809d0622065426385ab22c119e60738679144511be2ec846e88cb1194073869512a2089c91b892a8d2b039c06789bf06ae4dec447446581ce288c07388d308ca136c9508a0c88cb039c0678465137d19be0c088d28cc316344ce42df85be2672241c1271ea61c6c241465b885a13e232cc8c9092e230a317c42b0c5b4ab46ee46238da21b3c2e88665166117ae8c088b08bbb287c2488a088b9f284c24889fe88830e5c1ca916906ce11022d3c887092221fa2d2c8cd092223222c5c43110e111661c8839708b114be2ef86868a5b0e5c1ca84d71e5114ae37c86e313a114a62ef81da8a4b0dec8d1451d8dca477a178c397072a13dc17887f3060a1e72178c397072a0bc41858f28857b133415e451b89d60af21d6c3f521b50cf620b87b108b1039e0c283ad01ce0cf44e8887107fa272c21c806081cf06141d680e7136210bc438433d830a1abc1d680e71362060c43888c1085e13741c88397072a02dc19e43fd87220e541fe44d1a40e367a25dc18111c91106135843b88f235821d6c3ad077b1bc427185e508721c7c28343ad88720ef41d684c90df6491a1dec18301ce)) (q (ReplayFast.packedGroup 6 0x2c0c18a54821f0d5c8cc406380c604e437a8ade80c7018c09c86eb15bd018e571810f14f22b841a18273151a0d940318abd03aa082480a41398016295409c814d02c609cc5464163832a2b840a681bd099a2b4c2e5836503f610ac2168ac902ee2a7c7aa874510761b442e8816315bd05de13385cb02ee190410380190b2218620fdc19515c205340de84cd15a6172c27c87f50e8e3d5454f880715bd06560ca8ae300161d8c52a41d586ae0d0c8cc41958686018c55e944d00c62af42168ac9041220fc93286650a022b7a0a6c00b14aa29e40318abd029a2b8c4009365151905360318abd246629e209cc76315c5018e005818114a9002e09c800b24520532005c06309ae2b7409c800b0de210e456f816fa3be17943388677031200642ca861880c72b840b78add0686002c4708a8d06c6018c55e93090016238454683630de205cc065885682df13c40a6c00b02d6033c0c3413980c62af41ac92cb14f1018e067800b800e04e455e8063151a2b8c26e836711060cd4a2c83850f4a1e9c896883b0e8e3b0475b86d102ce03f406c80d704b200e4094800a827309ec0318a8d14f204e44008abc8273018c5468a7904362b8c1b386af067e36643a2838b0f3204a414088d1155d04a61b386af225a20ec16b879882470d141478d59001902760da910100a5018e571836700c629e404e8add030a048a04ec4f102d60272091d2cb1579043e91b8ae0813b09dc0c34063800e094c1b3888304e22af419a83850f4a1e9c89687471d823adc97f8063222900363a9883f1ac23b04332811f0b5d002e90c922c800f002c04e8007112a48c40068a34813b002c0ea4071887e14fa005c00b080e06541cb8395021e120c03882bd1e521ab452086f5063d01c60058407021e287c241809d13a20cd40038195072e0e54038849513da048c3ce87a5070a0d5c1aa895d261626ba091c00b080e1ab41828a40821f101c0058007013a27449b1895d27022282038c335032a0e5c1ca80711e5103ce37183f081cf1d143f9882d0245002e9cf8007800e06541cb83950016039c46685a509a6236407987a50f3a1ab408788de81e7001c0ca800b01ce233424a88c311b2169404e88c1066a101c47280f311763a1417982f7116a2294675864f035a43dc45586e3246e237a079c007032a002c07388cd11b2134c2d2809d1182101c4728397072a19ec079879d0e8a0c3c8f485eb11bd03ce003840711ca0e4c35688df0dc6387a073c00711b2001c20392a111c9002e003809d11820cd40ca80e711be002c3d387ad0e8e44d43d192ff275213ea005c00711b2001c00588cd01ce237c04e88c1080e239494f85ea8017001c04e88c1080e0654288800b072e143c1c984d31a0e0bc43f987f50faa1d1c23f93ff222a0b4c0948741104a19b2073c007080e239437280e6813b033c04e40e78726438204ec007080e12ea006c19508620ff2003c195001a14b43568007113a001c0ca800d0a5a1ab41ce89cb09ae13dc3f9912d256e170c49a827112b101c6185919e801b00340ca84d7072e0e5404e80e70d5a0d0c254879b065a1d3c41b87f523d6464403880cf136d039e04e800d000e06545028491146a4a8450c409d800e027435680e7146a001c50c92a10019039e04e86ad000e065426b80e7225a1fcc27c84311139039e04e86ad000e065424a89e9146a0c2c00684d7072205c47a9811f08f226a41ba867b0a9a38041d5823a813b0034003819509ae0e5c1ca84a90f361d6c41b80e7013a18a48f580f31ea628d44d4867b0c9618ec11d40f3872a0e5c0ca84d70f3620dc073809d0c5247ac254875b001a001c50c80f32226047c3ef8a3481e7001c1ca8397032a135c3cd883701ce027431491eb001a033c4e540e7832a135c1ca839709521d3c003810505be4b3408c8986813b065426b8395072e12a43ad800d000e027417f833506760d0c13589cb130e047c2a989a91ea6286421f84e7090d02760ca84d7072a0e5c254874f0f3620dc003809d1a1a150c44e409d832a135c1ca839709521d3c0b3832d0fea104c27c4071872a0e5c0ca84d709521c848c6400d800e065426b8407072e0e5452086ad068612a43cd832d0e9e20dc3fa8122800f001c006843f099a01c407384e701e6153c09c814d0a761a1c04e414d83f6121209cc4e706220c5c36f85ad054503ce273843f099a1ac436191610ca20c4418b82a3029a1b7a073c071080e28ec203800d0fde263419d800727d211444e881050ad501c620386e50dea28ea006c16b01ce00341bc84070a56271437481d4801b06540068e430a5900360038471032a135c1c8839707260e5418184a9065a1d6c3fa84f9085642d422083c7073a1184234800d05fe09ac2768172801b065426b832d0fea13e41c98391216a0e541cb84a90e9e1d6c006800b0a1e142c0b3813901de03cc1af816f1ec23a8c09780710e8235fc8734469880e225418488a088c311844e24441832a135c1ca8397060612a43a784691b321102234c34f076645e42aa86c488830654493849712450c0e1c98e1e83ab101c51d4007832a0e4c00381d50b9e0af43718e1f06050e760b580e706f30df40c343038606065426b8397072a12a4390918d032a135c19687f509f20c0c00381d50b9e0af437186b90b4e04e41af83788607001c0ca81d50b9e) (ReplayFast.packedGroup 6 0x4fc203412d80a204b4a07843109f61fd43a3927d18a504b6076923104e60144096843109f651143fa874709d63d542c2412d88621234a2284ec81db13c40c3844700a21d8c13980ed0952142c41f87f509aa13e42158a9115820d5c31140ed81da10dc223876300a210c41e3816b08e2436409f853f1fd6122c9108445025a0b248a840ed888e014432e80ed0976503c88240ed84e6111c3b18051086203b40b5847107b643cc1648373029e10747f983fd0f8110767f9841d220643842b487b481db10c4246944501d90f6e1ed848d08a1111e278818709e2014438185e5027e111a228c3db086613ec3fa87fd0e8e44d439084510a023d546364501a30249845ff445199b2460461644478c2e48821edc3db066a45041c187a70e8e44d42b08cbf24c2316a03dc5cb27e501460288161087e15348c391e10ce6151c00c405189e2061c2a6805104e613940de91cf04ce12b431c8019040e19f42c7857d091e01ec13c814f03bd014613992a100a2162c29d856b08a204fc223841786ca154424b86f30cca122a028c13f088e04fc23f92a10a02105c2ca80510a9d162e139854d0b1604fc23f84d5086213e43f9883b28aa19948f086a9088a165400c458ba54216142758331027e3ec43fa858b088f10dca348e7302a2111c04a81c88b1703b421884688b0b4e04601454d89e215340c3456b872632922b0d27d18b9106e27282730c02106a2a9d153193914ee29d8ca68a9b185c2a645518726327229dcc5722a632ea20bc5010a1614ec54c8abb082e2b0a29dc4d50a02154427b87f50ffa1d1c39081cd0a75154624b842d25f62b62285c50b15b5153e8f084450031153609f86012441045e21b84e5080e045c06f945289531d1c89a84a90a772b647aa8aa48a5b2b5c295caa322a62baa288cac71eaa2a6a287cf551531142e553915315dd14065638a9b22a62b3a246c433281e125c63180c319b504b6096806d0919013e179804e89db327c9c08c2689d7329c9c08c30821f0cc408744e7a0ca0b3c84844d18bca10dc38f441b886e106a261c441169912ee6298cb70c62328a25aca51092e294a1e0c3c122550d8637984c306c22aa2254caa324c22b5a253c5b1019907f60fe81f0856b1a64160400980120ad2249c35b06ca51da244c1c90907111ca34447f8cfa122a0bfc37702fd11a624b84fa82df19cc0b74461a80a51a220bc4970b0906ce25384168313062400c85950365114660d8bf5182649843ec870e888318c4593441ba3a6050c9104407886e0eba1cbc27b009906ae0c0804d80ce071402640f7869e06aa026c187009a002c654806726e21d1c3d3807718ca48c46708cdd06b61d2c39a80b706620dfc17982f919122e3c9b6859b019603dc07a842b085e01fc1ff8cc28327473c0c9432d892e0e8427a8607083501361cb804d001607ee2189444809b0e5c033800b080e02dc02681fa85a717c40c3404da7062f9c0269123065a2d5a0fdc00b00ce0b4c91881fb1aad101e033800b080e09cc1694407a46209cc9c08c38872f019c0058431072e32bc95c836d2566313c5e4939319550e76147848926da04f41b9928710410e5e0339231030d0b4e169937a832b0b1c007416f8b9a1714066406782de019c0ca8185195906560058067072e05be03380ad832a002c66f80ad04ee2f949538745225a30dc2e1818116a902b60338cdf032a2f940058cad015a1e5467340ad8016019c0ca8be5015a05bc6818ce282df05bc5aa4397a6f60d640c18b54832b09ec0ca43278676059a0cac27303290af68ae9370832b019c0568cac8263170c89687f309ae1152056c067186e4e040054067815a0614056806711c20e5c0058183064e4dea033c0ad00ce060c169839c80cf019c6578c15015a002c0c18131166d019e00580ad182a32ac9f280670e962f243bf82bc80cf1bc403340ad832a0df4056439da6f6002a0cac187073a101c005819526460cb6985832c832b101c6818273032907ee1ad81fa880f02b40c3800b26f60d6c1ab8355187230249068c3487fb0b1c09640ad815a09dc1ce43f185e20c121cec0ad072f09cc91b8bc8872b13e43ec87f087270dd43874391851651fa1bcc433256505e61a5815d051e04f41b9936d26b609240bc4271a43a4a9a0fec1fd1d0d02b600580ad030209ec1388c33251a2f82138c0cf08620dd43878b57187202dc06a827086eb4f743fa40ad801632a460a843106ea02b459b4375995232ac00593e50e8e1fd4387939f195d0c2e26e8359066e162494083850b7216d43d2883b24ca4a0c2b3861b06150dae2cd86a28617175c40a830a865b0d6c1aa8c8a864f0d6c1ac8b56800f001c2b042db800e0b6a18fc007064d022e003808a862f001c89c41cb800e072a007c007001d0c3e00387148617001c3f34305800e1faa181c007243d0bfe00387e885e3001c38842df800e1c1a16bc229028d0b4e1ac8357162d0af610d836a854718f4326820684e344646cb426b86ea0956378934e8477141486441fb86ae30e20eac2832391065691b8be282ef001c1a0836709f237443f987f5107644d46b08d8b0d7e186c2b3853d0b6e1ffa0b7c3330d91058e375816e829b09540264139833a2202033c43902dd018e2df80668017018c0058a55273e2b7a031c0630016295457184d503062b72031c06315ba))) (q (q (ReplayFast.packedGroup 6 0x6643759350850f50041ab83850f4e1d1c89a880114fe2a0497f93a905a10a169cf8c4481af1374357836304360ce46cc8745225a20ec3cc8ec105020a1c142811f05d6199436985d50ba6035a1f8c6ad27c63734986946c860f0d640074305826e4d12178c28303823d4c0938e6e852b032c183426f84de05ee14a817b09350a561ee83e907d63a5a146cea71cfa0f5c74d426fa8e63a92100cb0904022c920d2c4cd0c7e139a089c5c91b31036614a81130885035e10d83390af204cc75b85bd034a036406b83f084b7086c28a423f8ac220fa100c19d15e506461be819118cd07fe10d943f19ee08fa0d1c19d16f9065e37a82d681771bd49f985a5260502c6372852f08c9021e23786e504de476c3448196801f0cd42bb4007866a13741ad86af070a47143d287a70f564bfc88a912d10761dc405880bb1d8205cc9418d6101fa019400385d50ba6096412d82f1001e1c943bc81290c3a0c1414681a305f208040ff8581010d06469fa8b9282df10640b7411182220454016418f831e06443cc45e187423c2a2efc5bf0fe240fc41a40c186ae03022e6c19d1dd115de7aa82f90e51123610d86af0a2904ce05e81331b31016e1ab82f30506016c246454d81964f2a28ac0bd0542359202fc2f30506017a21ac43507f5126e85c90eb07ca3a9a1d3d465089a1d9a18fc0fd063d09be372846f074e145413741978d0a065c083849a84df177c13742a38546186214dc6af06ca09a43d086670cd217320c9c46f037a099c8e7819309560a6a1b5d1d908c6153429c42e1868616fc10d857885af0d343248807051e171c2e082e1024a0daa15fd21d200900261a5815d06e60a3c92f8ec3057e4d6c9ac8009024a0b5a14dc6390db2177c06640c98dca099c2378875019215dc0754229978650fc6074147851e0dcc0ae829b04520d2c9ad81468bbb18a49cc45cf86460c5416045cd851a0bfa2e2c6f50fdd0b5e16b8df4855b0c3415645b99b3229ca2dac4371e3116b66cc8ba48b5716ac61b41478c924d647618125028e40c22d5cc2927d230d22d4c5d12069169ea138c788b4b171c2e0812485d31aa417582e90b36163c98b459fa5661636215874707f1162e37384fa8b0b0ccc1988a6e872b10c41ca457d886e0eaa073c34301cd15e66cc80bd048515ae216843114e915861b286af27f1154634086028a9f2d8c3f88b0e8a9b15e498b453f907644b427292a91d82358425e8d6e8a7702dc96d445b8862510215cc4d308b5002615c800883271b8c0c944598dea1162294c6ff0f2112c637584b0872f01441cb45118dd614a214bc675052d142e34d85ee846f0cfc11b432586660c92280c3430f7904861aa812089fb07e43e944ed867e167a275c1f90ef5139e1a785cb0d9512a61ab83591635123e1ab835b15291196372846f069a0e9c07584ad0d8a171c083825125c50fe641f875308c90eae1b384e5225a20ec0b981710196047c21191d70ba24ee424743a7869a03ac3634257887e139421b859923c64f041fc83ab04ae081c88843a5874e0e941f844a790062eb224dc34d0ca61b12246c333105d10269f3864d019908c6204823088cf0cec8ee4447a686059a08bc599022e054207cc0f928d1014613d805088373ff49d1441780960eea1d7cfa703e63e220aac1f302a907d60fa848a858b188475941fda62616ba0fac4450d1d011e025804708cd07c60399204836306c4355416f8d8a05bc35241b187f20ffc012c04b2555007e00f802503e607e4804418983e207f474781f520a90096012904682ff1d4c8968747226a1fcc24d4055a3e201520bdc3ef07c63a4a028c4f100a2061a054ccbb2826365a028c071036201440bf8ac080a313c49af84f1030e02a43b1805102fe06c40bd813f031211240de4189827e1d8c65c8c19082e15aa0a1c343028505fe05483af00a105861329424829f13a409f817e815302a4278935e828720fc39788408153014427880a9028621dc08c870322da4f9c0b0414380a206c40a18ac109e201440548143023606c40c38157029e05ec13c86172742503c21882c51fce139c20d90b68287050c0c4942e883b13343c9441b98ea0e8463943db87f2012c1ff43afa6a24f9c1d7867d00310ebe35286a90c9a163c00c436186aa0d5c54241898b320d8420d4143a7ce13940c4847f0bc204fc0a1861723a50d8608d8117886e403c08b41b189e2061c03881b1086e0d820d8c44709e2061c02883db075e111c0d89419285643ca1d7c4f1030e04fc1d7836189e2061c20e8360858b0ecc2aa82c486c313c422381b12832061c028814f0d1a19941b08aec888f01442788187027e111c21b93e7285e11fc0c4444780a213c40c3813f088d1146302858f094d111e9f3847f003206243268595058a0ebc355416182c200620d8c4f1030e09cc20e805126ea06c40a7c82b0492053a0d8c33528ea0e120a7c34b051e0dcc0a7928b036207aa20ec09f00a1101ea3a937a87b7027c0bdc43726c604fc13c853f1ce6488424593cd088a05eca1a915085ab174416a412d887e4b02076cc951eaa312a028c4f1030e01c4278818701da0144918812d07b604fc29f8407095a06f21edd41907b62aec54c8ab9085a13f47aa43dba8322bb468b87f50e8e0f6c28843fd9eaa2b5a1edc42d288904b6076812d037a12b429f412d825a) (ReplayFast.packedGroup 6 0x27c588835925962e720bbc09f17fd050e04f8a8300120534588409f813e00240ec840704f608ac16b84d7028608545458ba31862251c0bb81a1086618a4a3f8c1e842b33ac10a827d1b05050e115814314da0e4c5d6414384560b5c26b8701068a0bfc1b3836102861b3c24b86650c061a941458a8885ff08ac16b84d7152a4acc0d084330c5251fc61342d795f60c7c52492b3034210cc3148408850f032c2d4422b868a0a1c380822b1756311454992a70e8a44b4760811f05ae30bc1a382fe85af3114549844b254e1d1c26b92b3256e10ac1fc946684571c0426b824d0c924fa422c82d70b6651fc1ca8367065a0e942d58c1f092a08aa196c4d7083208ac536832d151108ae26b8431045613d43fa8747254e16b40938b9e8833124424b8c20850f2c7457d8b1f049a19249f484d50b662c5405e8287081351fc5894407819e07621d2ca9327d22a2a08ac11502b50e76269824883b7144439381db0bb210221cacbad1862309c196c0bd050f10b4196409f850e027c0048b1b068a2a441ca8ba9072e135c1ce8454872b2a4426b8394873b1fcc3fa912d1ab23d4c1478c0c86eb0d0c21892b10a850d861a084d70d5a13dc95b87f50e8e44d46ac81670d7e0a041478239150a0d7c3bc431f89aa033c58f428780122c6c60c814d152102a6032831f02c9027e004809f1636310426b82870ab22a446168491092e30d41cb8c25016202a4621857d0e890a1e26b84f70fea1d1c548827b0151027e00482871636310404f8c35092230b4149803318864efc606409f983202c462184d700a2027c5d482d5a89e1e9415cc42b07550a1e0048b1b0cc6306204fc051013d076600491868117135c8014035806a022a04fc777175102069c9819680130204004809f03022fd204fc181150e10c404f8c1d183207640288179009a3014249828683b3027c60e84d5150e10c49598ba081534a9c5d44081815200241b0818101520024629939f05aa014405480090302315c62792b918a60e4c62a85cb069e0d94357896300f61bd43628c4d239e18a431c948b092210f421880b728ae1bcc15c87f30fea1fdc3ce85d50ba61994333866b02121f3c39a84030032311c22b80fb027a0bb40ec83a501022dc216ac0a900120b541b0c18115310b5616a80a9001206045d79231251a315216ac1810152002462b8361175d0b463fa948a8153027c05442938dca1fba0f3ccab092a326a054c009015206045608cb906ca0a4c02881e70cca15742d34293886213549598bcc81530604054424989224ada0f3c431124102a6004829304924e4c1cb81e7194e522c3fa8747015109265628bd1067e086c95380b50e961dfc11e819b19d6329c56292a70e8e1fd4a45804d08b232ec0d086290586514412491a285270024168805102f201340f3829315760b54554429383ce4e4c0bc839306e9079e1a5811926d6193c8c2916d265a1d4418d8293086e079a1bacc7b194a0b56335849104d10b4600482d114e60dd437a82d486eb29cc18186490fde201c3c880c5157645e455c80bd0bc10c0e53982d5a46e2b0a168c2d10dea0c0a168c375009a0d941688393179e065c5dd8431050d0b461b284d5254e0b54168437588b20c0e181836189aa07ea181c393179d0b4610d92b30d9a13b214dc66b156507ee21892b281ff13541ba84f681130d94357821b067e341ca2b826901121fcc3fa87fd0ba619ac2dd87990e8e06e414d80ff02c9032619987ba801303240048bff03f603240048a9083f70324004809f03f6310a064c00901924e0455140c9a7020b44004836106fa014443b86b1060603240268357066a11921b0c35707123a32181c27907390b46004938115d60d5c168839709a6082619b820907090b465758357066e0e143d3874707124bfa0c9d2a717e104869538bee80130024090819305a24e4c54142d1866a0024090819327260d5c1cb84d300f6233c54e419382420e5c0049381272601ec37a8bf903261244601875d26e10486004837d02420b44541819701e61bd422c8361150a2a543f7804d0cd62a2c24886f285a3048400482d1100229ba168c33506fa065c07986f508b21fbc026835708c90a1e3358920824300249c08121050e2e72090c37d08b204840264285a54e1d1c3fa84d308a904860cb80f3086251d4269945c801304840048c01050a2a0c21882d0850f1e54142d39f180500261428179050e2a4c1b0841900122a52143c28502f210642034285850a2a4c91b8a6c850b4e7c14284a706b613549408589039a0b44314853d0f4a10cc41d86d128aa168c33285670c36175c9ab8813128a0c0a142cbab0f2a0a12090c28702424e04552846f072e0d5c19b84d32502467c9488629092a19949ab8a9a82434e04143839709a60d5c20c84e7066e140409088cf15b5048619b834b072e134c1ab8ceb0c9e51ec0d68ab714d60484104c7a704124662280c35700130cdc1cb84d3233e4a0494884950c521994335800926ae2aaa273c39706ae2bbc19a84e722525152273c6650cd6157455a42ff8c9e4614a3d86a50d560a4c2c78696850f4e041438aa514de0bfc237d39f154d0bfea1f87a510760d5c2c485bb0b6e4a0443284d50da251542ea861b05fe20742808636850f4e04143446589a60e148cf87a5092220ec221cadb1a762ab2143c2870833)) (q (ReplayFast.packedGroup 6 0x27c05881030b8a03cc0cb85f3291620040508c7482070034324829d005602c408184950922171437a879117a5046e238813b0269040e14e802b013e0d8c00680b1048a049c0798119032e19941348bc2807b0034019c6f9049a192408d400d801a00cc14e802b0012052c01e400d801a00cc14e802b0012027c0bb85591675021ea1f8b00807b0a7401e803380660a7401580b1013e021c0458360810f04c453e4033853a00ac04f800d0162195475f85b3010e040c01981ff03361e1a019c03318f20afc7a94103853a00ac058800d00662f049df829317e103761b184d324aa13dc12287fd024e1c84081943f14e1021e2ac800c80a750fc67b80c8801b0a7401580b109a611c4004800d16a6021c14e803d80560024585400d801a0a7401580b108e2002404f8363007a0a3c029808b282e341c12287f50ffa047c3a3872128be50fc0828ac1068a07f2045c27122b5014e238805324aa29f201ec36308e200f4a0b8245024e2aca01ec471007a0372006c29d005602c42698471001200345a98b0b010f4adc52c400d829e021c14e802b016211c404f800d01ba0e540458ac0829f0a7401580b108e200240a78b5305ae341a0a7c29d005602c42698471013e0d8c0a7800d01ba505c68382450ffa049c390943f0205037606e9254801b1bf4067829d0056003404f403d88e24954067803c829f0d8c238805324aa09140938a70829748dc5af40a9905a20dc896874d02e244b43568173031e02a20a4c431150102861af93bf024e02846534141a77e049c09a8244827712449df8bbc826b2f7c2488be682432f1c2488bc8823718243554119869a1bd432486c7095a1b1435192e30a45045653b8a7d14e61244184800a82230d6c8014101a5ce23445f940e389ae0bfa029c05317c503760a694068157135c0fd405389222f6a01ec97116a612449df8c84806f00dc1628e8e806f00dc7a4901a806f07dc3109046805709dc27881870056340c01b402b806e00ac0c084f101d24da201dc12115d500ae01b85f104ea00dc05583a902a600ec01e8053237a0ddc8b593e106460c5401585cf2626187c09a82ba8157037407181112849014e147813d02820ea4a1280dd022100f62779188806f4c2c13a8036807704fc08a814e806f00dc690937302ae046c01d86ab0d4a173c055403b830200ec690815702364dcc9b180e909e200dc71c84cf0c9a18f418c814902021014066858f009a134c354803d0312014c21140ab86ee50940ad916b0bfa09b2029c42b03b613e201bc0c5030234849b193730156055c026824709a600dc1618053074e052c27c403783024d8c02684d30d22348409d937301d200ec2788703018a0ddc12981dd03ea0e94015826d237e15d4211842b023240bc24a8036874b06049b181dd03ea03a415dd40527a60aea0eec04d074e0e541d54037a05e00dc310910908ea439a0edc7f50e8e1fcc41d81db254e2db469d8b64829f0a440a74119874a13e2075c09502b500ee358834d00760a3c09e81410e12472c11681dd022203aa01dc1190c920d34074832d0dea17a401d411984ea06049b18119074e1fbc3068ebe874f0134269839509ee10c41d3411983024d8c2038395023219549824407a6c6060402683ab89f6052e3fa87470fe620ec0a58d3b18f2513c5e043a78fe620ec5768d3b15650e963fa87470fe620ec5b581da872b01342788971280e12441ad8f3f22462f6a196c6170c1e1b12181cce514b9090e19f824328e10b5698f87f4835f51941d3844d089e06ba160c3d521b500de7478f5d211e3c0401b90a684b33f9c23d90d083eb195c32181488203057408041db94c234ec53540eb86ee057472380eb0581064e0fa84868297064c57640b1872e02c40ed81430012002c094c0cf28d604c40fd8b068163076c004814305aa02c4067805106c6135c098814b14fe2a041a180e7225a20ec0b981711ac222dc12c811f0cca04a4181414b8262033c1b184d7065a052c896883b02e605c46b088b70196047c33285d106c21c0435486150c590d8691b8aea865b04c491b8aee8163014416a86fd08b202c4006431f8b3a0ffa006c0c502622bb40068a7c860716bc538400d817a366478087450e8e34dc0068ab285ff4ad46cc42d585aa0144067831f09aa0bfc523839316190bfe91b81fb14b50b5622c80b100a20b5416bc7f50e8e366458542d585fa10c452c41db809a050c00482ff05ae0c0c02881db08b204c426b8357065a0b541048a7e85ab135c16a943e865b2bbc3418a808607014422c81db06050c7e5b19237161d0c0ea0487a70f5a44d43d1940d0e1e153a16bc45905ae04c418142d788b20b5c59e42ff85fe0c7c0a1832d072e0d8c26b880104122fba196c3970262107405884d70116506453e8aed086e50fc1d587a486070144181431f82860bfc0988ac085ff00240a182ff00a205da17fc00916750b5e028940b149d05fe1a1817e8517086c93b41db8dd6076a115cb0d016a296a045c363011505de4008b0a8287027c0bb814304f62fd20bbc09f1506027c16b8c0105162fec1158bf5173a05dc0048b1109ae4adc0d084950c5251fc5fb42d7813e0a2c5fd822b17ea2e740bb80091622135c9f48bf909224adc541428b813e08ac5fa8b9d02ee0c246018a830012027c58884d725661634953422b8012) (ReplayFast.packedGroup 6 0x12f40234015a37a01c48e6801527ed021e0068017000a02249cf923102ea17940438095244206aa04ac4d309f21fd41c48747088d021e0068017000a02249cf923101d205d40048437073206ac043849503ce0e246128ccd0bbe2f5a02cc5e503861acc00a80710d121a1438f841f2222033425e83b108da155c02c408789a613cc3fa874724fa021a044c5e506f6070c918939f09de4db429283a9237a054c8e694610851021e26984f90ffa1c843fa87470b72021c29d844680e3149c31280a6800b060400b800500e20132002c00501120524218856b0302005c0068a6f14e600ac0458a7081130014218818101660014215801701ba02546cc80890e8e1e9c5608ab32616027a04ac42d246e36643a2874710761e9c69d80ff027a0dcc9b680d901be03940f5810b02b64b1404a84b9157103fe5548ab5077e515206ec00901d217a421140b3800a10c40068aa703022b146cc88010e8e2a543d3930b0e462ada045c13d26da036406f80e502160582002c18101ba134c00680f3000a2ed41b68a7c800b134c00b800d01fe0cec002944d0115001619d8a7328b613e433287f50ffa001405940ff94de2ebc1c9945b077e2eda079c00d150202845dc40dd89a619fa059c72114fe3d1412540b182562a22057cac300562ad2054c21b054102861a984f8811700341b68bae81132bb40158ac080a71254566403d9fd243c423b90d680670bcc1f84017806600f400b8181194500f601e8033002e2b5c02993811745014e8928c2c802f4e7c00b403d8066014c01e8181178d00f6045803300a60a1401e40538066014c56b8bdb22460d549858c8480a7340c00b4033802e00cc0c080530112454c3859231196d014e0198017066a014c004870b1eaa454c3a387a70d8248c4620409f9522021ea1f8a7c80a74d8c019c0330356134ca4587f50e8e3d54029403380660df402682bd291500ce006800b29161fd43a380330302143a019c00b29161fd43a3800d0b0a3d548248166802f00cc0c0809f0012005c1b68087194d005e04f8017030200cc5458a7715b62aec1b2943f09aa1e94a2e883b0856188a04fd363002f005c019809f03020034653836d1899027e00b8033007b060455d401780660df419a804d09a600f40048017010e0d6c3ca802b17462ef4360813d06e61e94a2c945d077220ec082843301be51540ad8bd30cca0c14132408797be44946184017807a002419a80331516123c53b8adb287e086c00b86af0f4a1e6409e837326da1e0c14a403d8066003401e80870f2a2ec4015930b1779021e5ef912306aa4c2c643403d8066003456d8a9d00564c2c5564033806600f426a80871eaa1d143a3883b0fea522c27c842b011606ac0c08431150e0d94311408ba6c606aa043c03d010e02269b18008810f1354029c181001a013454c8249175d00f6006803d0e961d1c39a87f52916021c02981ab030220ac5628bd1019602d48d04053801a00f43a387f500a60cec3a28181183a2b145e88c7d04360a0c1ae8799094a1152043d363001a00f43a387f5291606aa029c18118ad00ce0198009021a4e3c1be80091eaa1d1c3fa948b009a1e9c391810d066a08a441580cb00a61b045d684311031014e247945880670df4019800d09a61244a4587f50e8e044401ecf55154e4a9c5dc4033a6c60132015cd3b224e1c8a00bcadb155a08fc221400d81160a7401580b10012027c019803d010e1244050829d005602c4044803d013e00cc10d808b001a134c0048ceb0336005c1ab8333233207fc2098052802f005c59e40a190022cd2044c08b053a003401580b100121924043849509221bd42e28791167d021e14e803d0066022c01580b109a6002404f84f70fea1ff43a38721010d00f6067800d042a0a7401580b10112124424a803d0066022c006800914a62cfc1c88b4e81130a7401580b109a613dc3fa8747007a00cc0458009013e0c0c04492b714b500ce14e802b001213c40c3808b053a00ac0048a47001a02c41a280a9161e1bbc1b78033161a028424a8491160603cc58240a1853a00ac004808b06861ab400680b109a6027c27b87f50e8e44d48f58d5925ce365c6cf8d0d0c5214f41408aff016602bc082835d05861de411180dd01422c143158109039641b206ec2050db502a6045829d001a00ac0588009013e0854582849101fe09a458686650231022e14e802b01160762050d1571c71022e067829d0056076405480a1053a003401580b1013e03740808491068a0a3c8c2808b15b2048c56d410186d20a3c1a2829d013e02c4269925509ee1fcc3fa88d125ce2bba06ec0a9001a0a7401580b1013e0374248821501162b6c9df8aac81bb02a4050829d0056027c1b180b124aa09140938ab501122ada054c29d0056027c1b1800d0162134c23880a901ba14e433d811f048a05c424a912d0f4a04049c38121178a151471c410188c61bbc1b5820d2621037614e802b015203740ec40f38c9e43dc71c40dd851e028414e800d005602c42388345230a0374683948b026a048c5ee40dd86d20d1414787f302021fd2054c0a1053a00ac04f8363001a02c4269847101e612c437580cf01ba1254248812117a62f7419a879101521772079c29d005600242788187053a00ac04f8363001a02c423882150236050492a8a70814300f4006829d0056)))) (q (q (q (ReplayFast.packedGroup 6 0x5ba002c01101120014019800d003e135c073912d107600dc1ba803b106e44d43d184f909ee10ac06780dd07f2005a01dd1eb0c5251fc53e403780220224002801f09ae00cc006856b09f21fd43a3913527ca47ac53a862914fa1c04289401f819e007a006c00d161a29fc02c8bb680670044044803b000a4fa4266851b003e09dc06c401f801a2bf4587836d148d004600884d703f6007c0198360803f022401d80c5067e00cc00f800d099a1bf421b928904fa18242fc809d0846032c1ff807f006e02d42624037801a00da019d2370112033c00884d703f6022400f86030cca004401d93e902262bba00fc01109ae00ec044801f006607ec0718d9900a61d1400580cf041e2b42019c011011200ec00f93e9246e00ca00bc01700cd00ce26b8acf0dc24aca00fd237003e00cc00884d706f22bac019801109ae0de4044803b001a0d2437e84cd24e6031401bcaa314ce0e242e64033811209f400884d706f2003401d808927d22a943808a69013a067409c9045156a12547fe8066803f09f404440118112033c044827d012a00cc002801116c20db452c4011800a022401d8047001a0274008870128fe1664301862923d620dc3a692a7148a007c01b857b012209dc0f1401184562d7c57b809f0e0216647748603003e004413b869e806700140068032812b022413e80890076001405e80c5008e1bf408484cd069200349398ee9033a29141b68af8808f022404a827d008d02560678088808f001404a8a59168a011c5b04095801a00ec04e8089000a4fa438080a104ee0254528927915e22d2458980b5033a45dc10d82a1203502560068005011200ec050827727d21c0419c85130c52025441b87811b1608ac04f87bb16390256002874d0f46025432d40a196562c840238a4a812b135418140478866071a01dc03b000a02545828a7709ae00340238bb0812b00ec04a80a1018e022407580a70922019c18480f31eaa14fc3a240f3a2a62fca053c0a701d7135c044800d14de2edc0bf85c304ee050a06cca7d02622ea2050c03b012a135c06c80a114fa0e2488580ab88624ac2050c03b012a022437e84d7014e124405580dd01d60db40508551014229c47aa879105061d143148d37056103ae1b6800a815700ec04a808904ee029c248837d000a0c240558129174903760a480f281b30224006811114dd031e0068bb522a62fba055c115014f0cec06c40a194ea0cec24b80d8812b001401d8b0b000a02245238701001a2bf47aa87470fea031405b80a7086216d4581403b801a00ec04a80050142022204ac03b15ae00ec0448005001a025406e80ab16462d3c95381a10e8e18a406787f528fe0ca427c8433018d037691b8ad8812b00ec0448005001a0254050c0ab16460db40678b50812b022437c803b000a00345298a9d04ee031454580bd020500ee06e80a1012a03ac07c803b1ca2498201dc09501420374044800516be00ec3a280cf0a7e33ba07cc089000a003407c80ff254e1d14067853f18dd03fe22081a081f3003463640eb812a0034050852a81bb025405080f9001a14aa050c0a1011251fc0068629000a03741a086bd106e1d3406292a7068251fc31486bd106e1d343808f5501d6292a06ec0a1011251fc04a8701001a166402a85550a66180c332800501fe040403383090aa2046408d8277018a022418483c705b2106c05a80dd1dea3c8c0e88f0082370db45b14119965231c42e492a6820300340028089012a02843018665073a03fe52d8aa5067e03647aa84910e8a002c41d83091ac22bba07cc39d00cd025607f84d703f603fc0508119011200140808491001603e488687450e8e1fd4067809481f3022437e8349001a180ca3f859904ee0c2430f867d020e51e425684ab01f209f493d801f23ce29aa080c101023103fe050811b011202d406286fd01fd046e050800514b20464044910d0e8e1fd405e80c50dfa043476a860328fe187c322948b086e081c0a992210015046604480c50dfa00140068109015603aa088c277023503ae0758491017a3664551800b0e8a0c242a88f01154e34dc54b4109818a003452580b501ff10dc2188f18814303fc00280a1258e125c5a284d728064aca050c005001a028408484310b1504265288a9b02030cfc06c40a18202001400680a101d5036608680d8814302f408680a0820310cc2c540ff8112003400280ff0e02125c13b810902220c2408c84d70236040422d92b2823704c40a1411996420db45a44111800a12440448129083104260628005001a12d454d92df1512040e6a38f0104360d8c15041018b3e3d5207fc0890e02031405e8f1e81d7038c52540e1a9164dfc3fa40dd81ba454c2c940dd89ae157a06cc4d705aa13da063c0c7168d02ce156823c814f10b423440a1885a0e8424b80a10fea13cc25184a1067902863e387cf0e31027e594819d15ed025626b82fd05722bb2044c005230d021e87a90b9082a3c5a038c13701b1016626b80478862028200ac355002900ce57e92371651005e21d8ec0802b0cd41418032800b060400285e52462005c00680c506a202240ba8087085648849cf837b038605d407280df021648c400a80eb0392038406c8299237a1a4c8e69461277500569cf837b038603a40ba80e501be042c2f2923109de1acc0ae801501b2072438f841f00b2) (ReplayFast.packedGroup 6 0xb743d241d584a6071c1408285029a0cc406087a903a908a610f83d31d59087e100821d07d20f4474f421d87da0fac1604201851a39f41f783d921a5074e177908c836711d423b8ff682ef41fc84a84111dfd000e1ad872b1e5a1e9c314913500061aaa075c35b252500de1798283006e08dc39140bb885e0e8405b81b308b9027603b819a812b08a417a80f880cb09dc13d827100ca033c0984065812a0e3c1c6827d050202d41408077002e0ce47c08281030209bc03b80170672150c03b8017067205dc0ce823d043e087418684dd06ce08d42d982690e8a1d2c3a4912d10761cd43c68ec11d6e047c03280cb0176041408683170402027415786290d8a09b416d8d610ace1b4204ec077002e05dc17a8141048e12cc0ad809d00fe4b540e940bb8e921e3403b8017067205dc07585bf04d902ce3a587490efe1e340594095830209bc13d827104fa05dc1408077002e06741c7838d017609b493d904b0172183c12080950ef902ee396827080a709ec05d81d9053e04dc129834300a60aec09e936d01be0394085815b00fe02dc26242bb868641740ee405381964db40ee80d504e6050a002c08b00a602bc00282752702050215cc33506aa4d0409d42b3851e4c7209cc143038208aa07fc13901fe0482158c5f703fd06461fa804b247500160028190855b001419542a1800a0e0214ec00505c90a6e0028f2a853300145ae4295800a4ca20cfc005033d0a4e0029378851700144454285800a2ac2140c005151d09c60028ba684df001458c426d800a30f2134c0051299097e0028ce884a7001455f424b800a1262124c0050939091e0028c0a848b0014624423f800a31fa115c00518ed08a60028c8c844f00146474223800a324210ac0051979083e0028ad4841b00145a54209800a320a102c005194108060028c2a83ff001466a41fd800a335a0fdc005168507d60028b2e83cf001459241dd800a2ce20edc00514ad07660028cb283a3001464c41cb800a25da0e4c0051765071e0028aa08387001463041ab800a31920d2c00518a1068e0028c6883430014635419b800a29ea0cbc005177d063e0028bea831300145e5417f800a2fa20bdc00516ed05de0028b6e82eb00145b44173800a2bca0b8c00516f905be0028b7e82c300145ca414f800a2e5a0a6c00514c9052e0028b84829300145734143800a305a0a0c005187504ee0028b5a827300146644137800a32d209ac00519d904ce0028ae88263001461f412b800a2fb2094c0051995048e0028aca8243001462c411b800a308a08cc00517a9045682684771f85028e051934682270d6ca36411189961bdc283410f8d6a1adc066400380063e149cc4109a7f64f92081c005157e2ac41798aa0809f00146768c9118d6013c66b40ff800a454c65e40f9800a319a079c0051796494c65940e784de05ec073849b07c242fa073c3ed26cd03860028bcb27de3142061c005040102c600293d8815f001457240ab800a331a048c4c316bd022e0028cb080f300141c34077800a01da029c00500ee2b92028c29b15d9011e00281a3177d00261aa8f30800b03fc07c811109a6011c0048053000a0452004c04702120144004809106da00140798c42808f04240288005001203cc5438a91152a0d6c0158091150a2a4c04580470161014607c805100a60014084800901e603846184051800a042400480e11515001608880510009014e084836d00110146084800906da0142002c05100a600141b284d50411001602980ab00a20d94002839709aa042456080e710761b3c69d866515520dcc9b6813d00e2039406f82eb05da07240858313064609e40ad8079268e012439f86a881570424004805106ca135410480aa80a70144002839709aa042400480c30206014c03d80af26da04f4038810f01ca037c27c810b0dc209940ad4053800a0e5c02881090012030c081802b09aa2bac55985cb034a0d3c266936d00e21b2c0e486510032043c68b84f900a610ac2c883da821f0cc41b2919682072b0c03d8ac0818700141cb81030156030c0708ad881871bd42e591cf04ce18e410380190b1e186421580c2815700141cb80e1157502260e4804b08d501460848009021e1ae4028806709a6044404480f301562b12087c109001200141cb84d30232046c08780f315de01ec089411b89a6046c087c431021d046e07980e115b504660798005072e134c084800902320604055c0f3282602ac193411983022b1208ac0f306ea3112089c0f315d9044613d8004821341040024101a83a293a079c101273e03ca081cad707fa1d1c16840f3820248c40794101819e461a028c051000903ce07980ff84e60012079c0f301fe033c0028051009a134c1ba80ff019e0014028804d09a6022454840f3819e03fc0028051009a03cc56040ff800a03fc0808aeb2702089c620410181fe2bac0a68b5e81ff033c65b40f9872e0012079c4d306e903ae0ce8027047a16cc18682b32905038e14a936c81bb0a0c05340d9824a1aa2063d119064d029e10d825e81430cc4742409f85ea027a019c21b0065027e1b182f0812b44b441d8eb70a9a4a0a048c07b000902261ab820880b3124c60e835d18f9011e19d87f526961ff201dc33124c500de19d8f4680670cfc09940118b2a004200fc35d0515005e0a18bfc802317ec228400d869e)) (q (ReplayFast.packedGroup 6 0x94c008801f029204f40bc81c7005e04cc1ad8279029a0be42a08f2d26da037c072820f0c52042c038808902b500be906801e802b060400f40118336007c0088d0303321bac9068281050a00dc356818104a6016c9a881c68023007c099802f0302094c1ad801104ea053400a800b006a157404086652522052201ac19b029a0d6c04781c6802b11f4096823c8023007c017818104a60a1400882f704ea0532008c133003e06041298037050a0d6c357819b067e004408993e31b9a005411c9338802b0cfc00a8e852636071a008c133003e060412980370d720a141ad813503360cfc18a835101d63cb4332866b0c5201349f3813f0021003669d800d009900be00f8281030200ba00fc01f0266076c0c380350076011c13d819a808f0524145803706d2020406b81c6807700d40c3827b05c2066a01ac065030d00be12988010335007e0c386ef05f5007637d8210801f007c00784bb06b20864156801d003e12ec1ac800f19b24f943a387a72785003e007801f830a0ab2007c2ad001e00760c18090801f31b425d833706b20e143d3874702ce02dc5514009801e00dc004801d04f600dc03b801f004f0cec19a81a4803f00dc0048077003e009c122809d0349009e01b800f0012007403b801f04e60a6c013822b26e2091c3a387a70075009e14185430e8a1d1c896878f0f4e127c0a191c90cca009c28e8136804f448433580b303b9007e14d817b02e205bc0508542803b01dc00e817b02ea009c032817504360ce40b8818106ba098c0b9401d803a09fc1698077003e0a6c0138189052a447200ec0770d621bf41a4827700ca49ec0178181071600d40ef81e100360074290851f046500d605b80c5006a3b6c0e08033032d00d606180d5006a07047758ebb03ee07e436b8e631de202542cc9354806b011c122401f81620cec0d2400980123b8a00bc0f9015205fa004c037001e01e40c080bb003e00249b880b70e8e1e9c3a5877f0e6a1d143ea874d009a10f419a9231052a01dc0f48279013e07240e5824503420dfc35784d90cd61e742018275002e086c938832501921e6420580d305120b3407d84810069027e14a809f0446065c3578515043609d4123400980ee070c0048208803f06049188295003e1bd40029314803f060491880ad000a007a056c59b24cd027e3a3930680f300dc007818101760134918822b026e045c9eb8744803f0a5498a400f806e003c771818100f2068c113800903b1003e01b816104be007c13b8227013e04ec1af807903460bd40ec82b9015a003c158409f80f2068c0c080f6803f00dc12f81610206007c0c0813a803f058413682930206089c1ae807903460bd4141809f01aa02b420d827b1b5a063c9db8785003d040e1138079034603de0ec8331013b4dd424f4037829200dc13d819b013a09dc05e82810436090c2d9824d015d02760cd83490dfa0a140e380c5017a09f40a6927b05ea067476e4037815e0a1437a803702064e4c32487ef03361e44107942f018a02f42f08122806f094c37a809d038e00dc13380f70c521ecc107403783361bd41aa80c5017a023c694814d006e166c933820e813b1bd49c9809d0c921fbc3c8820f018a02f4a17812307423bda09ac4d90176002a08bc07724fa0692083c0bb030d006603b80188173080410f821d04523a7203ec51900f902ce05d804c804f041c0138f3b0349009e0838f3b004e50e43c04027846a038405c810701660434102816f004e0adc2d981d927e6022a059c339016605a2083c10700ee4c3c14d4107846a09fa082c505244103fe079814306ca04da079c35b06ae04c206dc6af0d5a04d205dc18303020034045800d26c605040069381015d017e0578057800a4dda024c253091e083c0a6800f038d00367fe813f068e003200cc1a5040a454c0ec400d820a04fc006918f01b60ed2006c13f001a12f4a34400d8306003437a84cf020e4d8c0c0805f00ee1c2c1508493020a015c07f813f08fe13a40ae84c7088a012400c820708ce03cc1c287ab0e6a02ec30986a68177017c09f84e90d3a113408b922101964d72024c183001a1bd4083810500be01dc07f813f030213a42ca81af022e122404980490536156c30780ba822f10842ff8460820f041400686f50306017c3858181022d02ee05d907920f60fa483e40bb817642441ef909a81770f8c1ee9092801b04140c1805f027e11fc38593630302041c2cd8595001a02ec31486a50ce60592006d3630302041c2cd81eb001a09fa0f5d3630302166c2ca813f08fe18e40b2c01904fd041e082805f030604fc23f870b030247c43558165020e1914066820724de0c54224916082cb1aac08bc6290177059403b80bb034a045c0d14165840a07f496481fe817701dc7aa810d0e961d243a387cb0fa21e9c05d8723022e089a05dc0bb03a1045e964804e80bf3ff402f8257020b166408b84370361017e0c1812326c61c2c0c08253066a0a04099813f09d20a1402f820f23f21d4433281c702061c8c141823680bf4d8c3858183050204cc0c08253020a116437a81c700be1ecc305819a820b060c9b1870b0302094c19a8281091e05248a981c72822144c0f5810502ca1d1c9cd41eba7ce0a4409f815b0586173c008804903d60c6c18882b480234ab435380110d4902868a680a0847b071c007820e846f) (ReplayFast.packedGroup 6 0x69412281cd0f4a20ec05d8d3b00990066006810300121ae400c810300121ae400a8187019e013c8a98209005602ca081c1030116033c00a800d004e4c3c081800501fe4472081c015022e040c07481a4822f03a41024103819e4c3c07f8015004e3d543a387a7070a003401d8018819f033c0c380cf002a017c004939f0d720014156808b11b6040a04fd17101cd000e00190b71d2602bc8554003822e000c04f90d0822f3a6c04a8ea480931fc45e6403582ee012401a41138226432487980c71d61044e08990bd01623a62089c07900063aaa079c145089103a608b805f26da03a40798112822f017c14c8113a6f6003202fc1170226017a08bc08b022748340c3410d88be508a01ec03d04b211e423a8fdc82173c340568f1682133c1478b80d31e29029605291b4820709148a9820881f71dbc3f240f98e86037a021c047008503d63e0916f01bd030e2b1806581be3ed406b404185960104842847b2139010623b81d28067005c0c2800c802f06040c280c304f602dc0628f351dd209f413b827b018a02dc0618065006600541c68f35019e067c85181b521d24404603927b0dae005c0428e631cca07cc736401781b60054032827b016e031421b947f002e0102019c03302e9030e06780c304f609f40c2806502ea05cc0a79337254d030e0c2827b04fa019403b80c306c6035407a81ed01f2072493e8745019e44b4890812a81f3086c12e8e810f0903d6032827b04fa01dc06180d5016e03d43988733225a1d1c89080cf1b3204aa07bc0f901ee2cd207cca5301f2179c5a840f994a608344709381162903de0c2820c81e3049c99e80c081df138400640ed809600ba018c04b00620ed2075c0eb01da42ec04a90ee81db028404790c481d74374858807921a900c6264803081cf0f1c2c140e5878e092a06fc3c70491035e1e383c280070f9400140d387c6000a042c085000503262178002818f0f8400140b987be000a05ac3a3000502c61f58002815f0f6400140ad87ae000a055c3d5000502a61e9800281430f44001409f879e000a04ec3cd000502561e58002811f0f24001407187d2000a02dc07100b5007e2b2801e80b351d402c40898a960642040c10f049d01ee378873c80f30f74001407183663fb423d90fc80b73f8486d847921c901062f680411cea3af2028c0e70802000a024c413223d002e028800a808303c40778e64806f0ffc05c8002806b05dc77b840f1df100461d080038022000c01a8c9f006e074201ac071000600440e8885f0022000c0e8803503062cca01ac0710022000c01a8c97008200ec64e40418082000c008883303a10106001801103a2137c55c84ad1e9e4f9201ac0110006325402080351572016c08f8049107e1d4c8908c1100e23584332900b189600ec2a940498022000c64a8041006a2ae43a392a7178a01c400180110e8e03b41a5828f0092074202dc0110006325402080351572074476087530e8e4a9c0768bc5051e01c41a580498f7e356464e40418022000c55c816b03a24ff462580710f7e012464e4011830a004413e814a80230614008829d033a048c05a833f030207ec032838b1e6a1eec10d80d50efa44b41309121025100de0018036802309ec08c400380060ef4008400380b601e4040807b00060d6c0209123123e0c2a040c00314ea48dc03dc08100f5000e2f3800301022b3c0089153158e217c0384003811200d40088081159e01c437f800304f20bdc531408995360d2c0408acf066e0d6c1594081838a004203dc35b26f62b3a03cc35b00f24dec528407983060046091937b06aa0d6c1ab8359006a04a408d801103f501c65668079193601c49d78b4480f306140554071830602aa02dc1290306016c64f8b49275e2b4202dc185025101260848b32808f12b4a43403b8d7200ec4068008807700ec2e385c1024a1bd47d7403b80761bd402391cf00b606f42579029019a163c06c40478dea012402380710c8a0362038c03b0dea012430c842b065a15b436184ab095e003405b832f0852032c88d404780761bd40248071099601e49278517076612bc2d8822f06460204308807b04fe011c0c38821041606ba03dc6f5249e145c03c83b3007601c425785b1045e0c7419184cb001a02dc28f80490c3210ac06280810c22019413e81b70d521a040c0808900f64b5c0a981e305cd0226044808f021a031c06a820c811f06840bd81ab03ce021426c858681130484086821480f73b3c7688ec91d8e3b2c0fc83e3029501e601d86f50092178a038c03b0dea08948b040498dea016c01d85950c2a163c2cd80cd00e209fc0248321099616c425b850680e316542c786f500b6033401d9479290609dc1c584af0d360ba419185b080b718e414b84ad0d85012613f8371045e16c425786c322c21a6c1899208807717f401d404781fe048409481d10232123408d403b8dea1aac8f88645040d00de38b8254806b00d46398185047d00d611f803503062cb201ac35926f62aaa017c3b71cfe0ed200fd24503e6204200ac077001b0034057401181d24b82006c01f0302004400a8253050a003417b82790299003600f8011002a00bc099828504a60d5419a83830f4a20ec006402f84a60a1413981990dd609e443a814d0cca0bdc9a881d4802b007c0178f2f0022051c00a827300f609e4024402f802a))) (q (q (ReplayFast.packedGroup 6 0x114c1558c62804b055c008801300360fcc006834702b211c42b1802f02fa0b2401284170a6600e484b8fd11f26367403690008073158c061806d004e3db2017c4711f8601b4061401b801a004c0ab8011068e022402f817d209e41340569050801b00342b7806f003611c4032802180260564002400d8026056400280210036004c0ab83470112056423883f301da00bc7f08fe30aca07cc29a800d01bd00be1a3808908e201ac167802f1f3e00d607e80f8805f491407d80de8043006c0ab8013068e012c1cf815908e23e347e5802b0aca00841f980ed211214d401380252115009e229809f01c900867e0913f201a422c0f7808280370044009815702b2006c842804b010a11c4010809903e2022489f8fdf1f3a436c8f690dc80430eb47ef81551f39006e009804b0022055c0ac847100de15bc1a3808900363f347f681f300420fcc06b80ed0f863fbc4078535276100867f683471f8244fc05488ad05863f9c5bc80270d55006e0098157068e02242b7806f02b211c400d83c5059e06fc3e087c5058e1dbc097923501fa0eba00dc01302ae0d1c241856f00de0634008815908e23e3c07e801b01ae09943e2809b061e00e401f8efb2932404200dc089213602a48488027213d004e01d801302ae4882009c0ed0036004c9a380208027004400985fd00b9008e07e801fa3ea035a00dc01b00ba055c241801b04ca51a426084bd095a122c042857307ee0204014401b82ae51a4256805f003603cc2458573010a1a74088401b8036009c00ec01d00e2033200ec10d014201e4857401b82ae51a425680850052007400f80d321cd004e009801b0131004601d8010803f027404a90fe803b42d407480ad219900460ac8097012600bc07f8023003e03b40ac8097012600bc008801d004209e4062401d803a03fc29680ed012209e406280b48023056407f805f02ae004483c8fd715660b3c1059056803f03b40ac8097012600bc07f8157010a041402c859b04f201a41058055018a14cc0108035016a00440438fd7003e415a05ac07900e2432c2098f0880d303b402c859b0546395a008c023012e06ec008821704f2031453b80bd0211008e10b8097037603b408a80230042034c0344023812e06ec0648115017603b4087802300d3082c04b80c903d211c482b856520f205640ab8f9724a23f5a011c0c5046a4d1c04d8023012e032404981e9016a004406980f71ec6034406a820b20ca06342b281cf0ed21d7c16f815f03ca06b408e8fa501fa01a208ac097037603248758097021b043485c410f81460334043410d812a434a066c0b9015a034c8554091822a39e408a80db01da021400e809100ee00a402384af090a142c12885cf2715024600e81150122036c066810d0ae6142c2d08213058504360428485238e011c2fd93d0819b007407680850b22064c087815707f6045c24291c70982011c222810d0bf603342e785b0822f142c3ab4115812202140a98043091615cc088c0770325036e088861301b5044621f946902ae00da076c0ed02ae183402140ff887e0442076c0ed01fe45e430680da81ff02141ff86050bea1c7c01440ed80a2181407f8112802b03b408a80a10029045683c8095210503b68429091011e41ea05cc0b9216e42b405490be817302e4868809d21d502e604780b921b5001607680048087010c002403180620012088d147000902960528004820f0e6c002407b80f60012023c047000900be0178004803b0074002410582220012081c26b000903fe21a800481e7202400240e984760012071c529000902fe05f800481c3217c00240dd91c2001206dc1a70009033e239800481670f9c002406180c20012045cb410009021626f800480ff1bec00240778de20012033c4e30009016637f800480af060c002403b88720012014c5070009009e28280048033140c00240178996001200ac07920ed00368b893b0801314c4002c00d002e0024002808a8013015c002c0091dc2077400a8157000a006403b829b007600140b780bb1a42019c09c91af022a413a00ac015001200ec0ec8027085600a2013c0150032002477081dd000a00dc2bf858f004e016413981e080b305bc309827302723a22013c01500123b840ee8005003201dc14d816f03120384953877304050056004801902de01fc0a88084801300640048005030d00260048337002a01dc14d911c802b02cc1ac835706aa0054681926d03e9006600c86eb004e0164059c299000a0a5202cd37b004f061c00c86eb026e00ec002822b03b202ec033934d1a75006600c8e570c9e009c3148547007609d40c380050332002402c80db04f24a040d2822b028603740c440a79b3229f2040c5970c0a17ec118808080bf017c21c80918122017c0a286010209024602f84e501e6141a02fc033020d014e05880a100f23a42027c45322cd003e296800f012100ae843808920ed00561378247000b00140c0805e800b060400a8005001a00ac9bb8136805700ac00a808a805700540028221001900560c08015005603a40294015802a009c006803b01b64c2c07f80b7009e068c0c781d904b609b2027c0ff027a0dcc6cb87450e8e1e0c3d3804f039a050c0c480e3014d013e6cb87470f4e1d2c3bf80ff034204dc098812b06fe0c04053402b830200660818009002a061c06780190342) (ReplayFast.packedGroup 5 0x402680050006055c01e80198ae6007c2d0400d801a011405180a4801b000c7728036800300340008021037645ec01d80368003000401d800d0226006401d80f30002184c02840218076036a006c437000200341fd401b95820bdc559400d8042165c21b80db00ae0eec41e801b0c260032010c0012851007e03e81032379007602581bb244a0edc32580590d55006e2f486d6802f005c03f84fe80273c5478780a91e35004600286130bfa003638f80f2800b007405c40038006014c00180051d2a023c74e400b8ae600cc3098615008e478c026800b001a43c401e90d7015e055c754400d801615cc00690df0156023c7578427218d0036005857300f2028405890b3084e3a82005c0330ae61854309804723c601342b8807b0b1e15d4005800d08ea43640588ea2801701340ab82ed007a0324005400da1c243cc23d80ab1fe6055c7584005800602ac06390ac800305640ab801100260d1c2459469090612fc2608445001a006c000802104ca3c94002902720be0eb47ce817d276a0b8c01f82c91ffa08b4275865f21b90016008801302ae0d1c010848304ca3c94000801b001a51a422284c1097e0224245815908e200140be93b505c60b247fe822d0cbe0b0c00f8f79009e40b200fc01f1f3e438c152802a803f13f40fc80231f4100168308f871ffe469c3b280de8003004c0ac800508e205640ab8013068e0224006801b0002007c02f848b07e603b4021802520d63f14834853500da158c06b87c3101e039a012c02520ce3f1c01385090a1a15a4837878920e2037c15484530119009e07a8d9c804b158c06f87dd0fc646a440780d700da3f2429a80e6803f3e247b58f8b00da030c05640018036055c008801328d2111426084bf091619941a380890906012c0ac805708e2075c03a817d276a0b8c04c8fb3005a0b243458ffd045a026c32f82c3003e00942b180df0fba46a406b800100da00bc27e8fbf0a6e009a017cf6909d63dc2012c471004a3eac7bf82a7164e0f046374025804a3eec0368034804b0a940128ff50057114c631401f803e3fb47d3903d004b01b407e802e803f007c7be8fa903f2008e1538b78803f158c00f8fb91fe200fc275401f80da008a00dc00d0026055c008834701120564238801b004a413c7c78fcd210a426c0be80fd00da158c164801e804b055c00880130906006c132809b001a51a426083470112122c1cf815908e2009401590511f223f3c0eb817d01fa01b480982c9005f48b40c5803f032900960ab80110026120c00d8265001a51a422284c1097e122c1a38159004a41347c681d702fa4ed4171900d1ffa08b432f82c32116)) (q (ReplayFast.packedGroup 4 0x3c00480110026136c8a48f53019600545358ab70006033c0458adb0bb60c1c5768aa726a2166406c401589b645240658003086e019c01484af0849004e02b8003086e297406e8a4900c6291c0b18a588013015c0088337225a1e940048a5d148a03745248a59018202cc52640098012003e02c807715d9002626d87530006033c00484d115b610f40078aed0c52038a008c003086e00cc0088ac500ae004c3a987470b72058c560401382060402008c003006603bc21b84d9158201642cc8057017e00a45278abb06ce10f407186a90c521994007883f0ea605b41438eb6801f0d0c3a391350e6e059c20686ba801b000c0d480e28017041c0014005800610dc04b831e800700ec0028003003a0042001c005006e000c070917a800b00cc005800504f20e22005c005001a002c10b8013021602840388f108017002c0078f0d015e39a2007c0b10142399a005cf151e1e02ac73540058042008c005800302b2015c00280150aea16842a480171cf211ac00780ea802b002c0018157002a008400c82ed0192006a00cc00b000a000400c400b804200040268023001600dc02583b7013201cc03a801f0082016c054807103e6417a011c0c914cd00860108001009a000400580370096055c0ac83b7007a00c403e8077008d002e005903a8043) (q (ReplayFast.packedGroup 3 0x2c2c3d3837f020609e457a400d80ae00cc59d4007800e002e0198001000a002c65b8009a7ca00cc0058cb700ae2cec00080050e8a1d3c896883922b630641398048800f001c1ac800126f60012003c057000200142f38b6080030004019804c800b0014005803300122b0c534833500ae296c26d8359000e2bbc06e8a9301e2040c55a40078012002c0198ac314d2015c52d8899001a001c549400d80160024575805900ae296c0068eb7019617a4045400d8ea61d1c6cc827314fd00260068a6700220cdc004800f001a21443a380a70d5a0d6c0dc800704e62a42006c011001a0022007c0110012015c0068a588013) (ReplayFast.packedGroup 2 0x10006166402c843701c206c2000c057000610dc003806100022d7c007800a800300040028009001a003e00380dd0002001405b92ff0e8a44b47a9915b02063032006c00701ba015c0198001000a003419a84a9163602dc97f80630e8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29769 : (runProg 6 (evenMask 217) (s29769,get4 s29769 0) p29769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h72 h76 h80 h88 h92 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z7493,(R u1 Z3 1)⟩,⟨(R Z1011 u24 24),(R Z4664 u60 60),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1870 u108 108),Z5519,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6563,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z147,(R Z4024 u72 72),(R (R Z7696 u64 64) u92 92),Z147⟩,⟨Z1254,(R Z4812 u72 72),Z1254,Z1254⟩,⟨Z2212,(R Z5669 u60 60),Z2212,Z2212⟩,⟨Z3035,Z6800,Z3035,Z3035⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R Z7825 u108 108),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z5211,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2476 80),Z5980,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u120 Z3308 120),(R (R Z6991 u64 64) u92 92),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4459 u60 60),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5375,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2644,Z6244,Z2644,Z2644⟩,⟨Z3533,Z7212,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7524 u108 108),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),Z4692,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5545,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2927 113),(R (R Z6600 u64 64) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4047 u72 72),(R (R Z7722 u64 64) u92 92),(R u1 Z206 1)⟩,⟨Z1310,(R Z4833 u72 72),Z1310,Z1310⟩,⟨(R u45 Z2302 45),Z5733,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3099 u108 108),(R Z6854 u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z524,Z4330,Z524,Z524⟩,⟨(R u93 Z1492 93),Z5237,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6030,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨Z896,(R Z4502 u60 60),Z896,Z896⟩,⟨(R u38 Z1723 38),Z5420,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2678,(R Z6374 u108 108),Z2678,Z2678⟩,⟨Z3596,(R Z7262 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7549 u108 108),(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),Z4731,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5584 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R (R Z6650 u64 64) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4211,(R Z7749 u108 108),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1356 u92 92),(R (R Z4856 u60 60) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2324 109),Z5773,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z6894 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z546 76),Z4375,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z5271,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3428,(R Z7094 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z941,Z4536,Z941,Z941⟩,⟨(R Z1788 u39 39),(R Z5451 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2762 120),Z6436,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3647,(R Z7319 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3994 u72 72),(R Z7599 u99 99),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),(R Z4787 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2179,Z5633,Z2179,Z2179⟩,⟨Z2997,(R Z6712 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u103 Z342 103),Z4248,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u103 Z342 103)⟩,⟨Z1386,(R Z4892 u72 72),Z1386,Z1386⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5856,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3263,Z6951,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4423,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5311 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),Z6178,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,(R (R Z7144 u64 64) u99 99),Z3493,Z3493⟩⟩,⟨⟨Z984,Z4572,Z984,Z984⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6524 u92 92),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,⟨Z3729,(R Z7364 u99 99),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7500 u64 64),(R u1 Z9 1)⟩,⟨Z1019,Z4671,Z1019,Z1019⟩,⟨(R u109 Z1917 109),Z5526,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6570 u99 99),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z164,(R Z4028 u72 72),(R (R Z7700 u92 92) u99 99),Z164⟩,⟨(R u29 Z1266 29),(R Z4816 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2238 u108 108),Z5693,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,(R Z6817 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z466 14),Z4307,(R Z7842 u64 64),(R u14 Z466 14)⟩,⟨(R u29 Z1474 29),Z5217,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩,⟨⟨Z830,Z4464,Z830,Z830⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5380,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2652 u60 60),Z6264,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3542,(R Z7220 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7533 u99 99),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4703,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5566,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4194,(R (R Z7731 u64 64) u92 92),(R u65 Z233 65)⟩,⟨Z1323,(R Z4838 u72 72),Z1323,Z1323⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5738,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6861,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z533 u12 12),Z4350,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R Z6059 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩,⟨⟨Z907,Z4507,Z907,Z907⟩,⟨Z1736,(R Z5428 u60 60),Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R Z6400 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3616,(R Z7275 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,Z7559,(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),(R Z4770 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2133,Z5593,Z2133,Z2133⟩,⟨Z2985,Z6656,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4227,(R (R Z7753 u64 64) u108 108),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1360,(R Z4862 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z5781,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,(R Z6906 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z551,Z4394,Z551,Z551⟩,⟨(R u93 Z1530 93),Z5276,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),(R Z6100 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7100 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z946,Z4546,Z946,Z946⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R u120 Z2773 120),(R Z6494 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3674,Z7327,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3999 u72 72),(R Z7612 u108 108),(R u1 Z101 1)⟩,⟨(R u88 Z1184 88),(R Z4797 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2185 u108 108),Z5645,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3016,Z6723,Z3016,Z3016⟩⟩,⟨⟨(R u103 Z346 103),Z4254,(R Z7789 u99 99),(R u103 Z346 103)⟩,⟨(R Z1408 u92 92),(R Z4897 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2421 109),(R Z5866 u60 60),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3294,(R Z6958 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4430,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1580 93),Z5322,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),Z6196,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,Z7174,Z3500,Z3500⟩⟩,⟨⟨Z989,Z4583,Z989,Z989⟩,⟨Z1835,(R Z5500 u60 60),Z1835,Z1835⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6534 u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,⟨Z3735,Z7375,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7515 u92 92) u108 108),(R u65 Z19 65)⟩,⟨(R u88 Z1027 88),(R Z4682 u60 60),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u38 Z1937 38),Z5532,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2883 120),(R (R Z6576 u99 99) u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4032 u72 72),(R (R Z7705 u92 92) u108 108),(R u76 Z176 76)⟩,⟨(R u93 Z1286 93),(R (R Z4823 u60 60) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,Z5701,Z2243,Z2243⟩,⟨Z3048,(R Z6839 u99 99),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z488 76),Z4312,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1484 93),Z5222,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2502 49),(R Z6004 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3325,(R Z7003 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4471,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5405 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2660 120),Z6280,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3575,(R Z7242 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7539 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z4708,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2045 38),Z5571,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z4199,(R Z7738 u99 99),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1330,(R Z4844 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R Z5744 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6868 u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4360 u60 60),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1501 29),(R Z5255 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z6068 u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,Z7055,Z3392,Z3392⟩⟩,⟨⟨Z926,Z4515,Z926,Z926⟩,⟨Z1758,Z5436,Z1758,Z1758⟩,⟨Z2731,Z6412,Z2731,Z2731⟩,⟨Z3620,(R Z7309 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3963 u60 60),(R Z7582 u92 92),(R u65 Z68 65)⟩,⟨Z1146,(R Z4774 u72 72),Z1146,Z1146⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨Z2989,Z6674,Z2989,Z2989⟩⟩,⟨⟨Z305,Z4234,(R (R Z7769 u99 99) u108 108),Z305⟩,⟨Z1369,(R Z4867 u72 72),Z1369,Z1369⟩,⟨Z2382,(R Z5840 u60 60),Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z564,Z4403,Z564,Z564⟩,⟨(R Z1552 u78 78),Z5297,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2554 113),(R Z6128 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7106 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z960,Z4551,Z960,Z960⟩,⟨Z1823,Z5463,Z1823,Z1823⟩,⟨Z2787,(R (R Z6506 u92 92) u108 108),Z2787,Z2787⟩,⟨Z3710,(R Z7350 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4007 u72 72),Z7620,(R u65 Z115 65)⟩,⟨(R u88 Z1229 88),(R Z4801 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨Z3026,Z6729,Z3026,Z3026⟩⟩,⟨⟨Z360,Z4266,(R Z7801 u108 108),Z360⟩,⟨Z1412,Z5198,Z1412,Z1412⟩,⟨Z2435,Z5935,Z2435,Z2435⟩,⟨(R u120 Z3298 120),Z6965,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4444,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5341,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z6212,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3512,Z7185,Z3512,Z3512⟩⟩,⟨⟨Z997,Z4650,Z997,Z997⟩,⟨Z1856,(R Z5507 u60 60),Z1856,Z1856⟩,⟨Z2831,(R Z6542 u108 108),Z2831,Z2831⟩,⟨Z3756,(R Z7380 u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7520 u92 92),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),Z4687,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5539 u60 60),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 Z2887 120),(R Z6588 u99 99),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4041 u72 72),(R (R Z7711 u64 64) u92 92),(R Z190 u72 72)⟩,⟨(R u93 Z1299 93),(R Z4827 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2264 u12 12),Z5712,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3079,(R Z6847 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z501 76),Z4319,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,(R Z7015 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5415 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2671 120),(R Z6358 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3589,(R Z7250 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7544,(R u1 Z40 1)⟩,⟨Z1105,(R Z4726 u60 60),Z1105,Z1105⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5576,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2973,(R Z6634 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u38 Z263 38),Z4206,Z7742,(R u38 Z263 38)⟩,⟨Z1350,(R Z4849 u72 72),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z5751 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z6887,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z542 76),Z4367,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6076 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3413,(R Z7086 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z932,Z4530,Z932,Z932⟩,⟨Z1762,Z5442,Z1762,Z1762⟩,⟨(R u38 Z2751 38),Z6426,(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3641,(R Z7313 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,(R Z3986 u72 72),(R Z7590 u108 108),Z87⟩,⟨Z1164,(R (R Z4781 u60 60) u72 72),Z1164,Z1164⟩,⟨(R Z2158 u46 46),Z5612,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2993,(R Z6688 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z317,(R Z4243 u60 60),(R (R Z7775 u64 64) u99 99),Z317⟩,⟨Z1380,(R Z4887 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z5850 u60 60),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3258,Z6924,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4415,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5304 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6150,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7122 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z971,Z4564,Z971,Z971⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨(R u120 Z2815 120),(R Z6514 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3719,(R Z7355 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u72 72),(R Z7689 u92 92),(R u65 Z126 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4807 u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2199,(R Z5660 u60 60),Z2199,Z2199⟩,⟨Z3031,(R Z6747 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4286,(R Z7811 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1424,Z5207,Z1424,Z1424⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5964,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3303,(R Z6984 u92 92),Z3303,Z3303⟩⟩,⟨⟨(R u80 Z757 80),Z4450,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1594 93),(R Z5349 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),Z6224,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3524,(R Z7206 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z1004,Z4655,Z1004,Z1004⟩,⟨(R (R Z1865 u99 99) u108 108),Z5514,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6550,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,⟨Z3762,Z7390,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R Z7494 u108 108),(R u1 Z4 1)⟩,⟨(R Z1015 u24 24),Z4666,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5520,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6564,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z154,(R Z4025 u72 72),(R (R Z7697 u92 92) u99 99),Z154⟩,⟨(R u29 Z1255 29),(R Z4813 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2215,Z5688,Z2215,Z2215⟩,⟨Z3037,(R Z6805 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z455,Z4296,(R (R Z7829 u64 64) u108 108),Z455⟩,⟨(R u29 Z1470 29),Z5212,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2477 80),(R Z5986 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3313,(R Z6992 u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4460 u60 60),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5376,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6250 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3536,(R Z7214 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3855,(R Z7530 u64 64),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),(R Z4699 u60 60),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5546,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2933 113),(R Z6602 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4048 u72 72),(R Z7725 u92 92),(R u65 Z221 65)⟩,⟨Z1317,(R (R Z4835 u60 60) u72 72),Z1317,Z1317⟩,⟨(R u45 Z2303 45),(R Z5735 u60 60),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3100 u92 92),(R (R Z6855 u64 64) u99 99),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z525,Z4331,Z525,Z525⟩,⟨(R u93 Z1493 93),Z5240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6032,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,(R Z7026 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z898,(R Z4503 u60 60),Z898,Z898⟩,⟨(R u38 Z1725 38),Z5424,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,(R (R Z7264 u64 64) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7550 u108 108),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),Z4732,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2116 109),(R Z5585 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R (R Z6651 u64 64) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4215,(R Z7750 u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1357 u92 92),(R Z4857 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z5774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,Z6895,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z547 76),Z4378,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5272,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2531 49),Z6092,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,(R Z7096 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z942,(R Z4542 u60 60),Z942,Z942⟩,⟨Z1789,Z5453,Z1789,Z1789⟩,⟨(R u120 Z2764 120),Z6440,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3649,(R Z7321 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u72 72),(R (R Z7604 u64 64) u99 99),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),(R Z4789 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2182,(R Z5635 u60 60),Z2182,Z2182⟩,⟨Z2998,Z6718,Z2998,Z2998⟩⟩,⟨⟨Z343,Z4250,(R Z7784 u99 99),Z343⟩,⟨Z1404,(R Z4893 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2411 109),(R Z5860 u60 60),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3291,(R Z6952 u108 108),Z3291,Z3291⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4425,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5312,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R Z7145 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z985,(R Z4578 u60 60),Z985,Z985⟩,⟨Z1832,(R Z5496 u60 60),Z1832,Z1832⟩,⟨(R u120 Z2820 120),(R Z6528 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3730,(R Z7365 u99 99),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R Z7512 u92 92),(R u1 Z11 1)⟩,⟨(R u88 Z1021 88),Z4672,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u38 Z1927 38),Z5527,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2880 120),(R Z6572 u99 99),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4029 u72 72),(R (R Z7702 u92 92) u99 99),(R Z165 u12 12)⟩,⟨(R u29 Z1267 29),(R Z4819 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5697,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3044,(R Z6831 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z476 14),Z4308,Z7844,(R u14 Z476 14)⟩,⟨(R u29 Z1476 29),(R Z5219 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2493 49),(R Z5996 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,(R Z7000 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5397,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6270,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3559,Z7221,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7534 u99 99),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4704,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨Z2952,Z6612,Z2952,Z2952⟩⟩,⟨⟨Z244,Z4195,(R Z7733 u99 99),Z244⟩,⟨Z1327,(R Z4839 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R Z5740 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6862 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z534 u12 12),Z4351,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z5246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R Z6060 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩,⟨⟨Z908,Z4508,Z908,Z908⟩,⟨Z1752,Z5429,Z1752,Z1752⟩,⟨(R u113 Z2713 113),(R Z6406 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,Z7280,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R Z7560 u64 64),(R u65 Z65 65)⟩,⟨(R u88 Z1134 88),(R Z4771 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2136,Z5598,Z2136,Z2136⟩,⟨Z2986,Z6664,Z2986,Z2986⟩⟩,⟨⟨Z300,Z4228,Z7754,Z300⟩,⟨Z1362,(R Z4863 u72 72),Z1362,Z1362⟩,⟨(R u109 Z2358 109),Z5782,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z6907,Z3209,Z3209⟩⟩,⟨⟨Z555,Z4398,Z555,Z555⟩,⟨(R u93 Z1531 93),Z5293,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6104,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,Z7101,Z3455,Z3455⟩⟩,⟨⟨Z953,Z4547,Z953,Z953⟩,⟨Z1820,Z5459,Z1820,Z1820⟩,⟨(R u120 Z2775 120),(R Z6496 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3675,(R (R Z7344 u92 92) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4002 u72 72),(R Z7613 u108 108),(R u1 Z102 1)⟩,⟨Z1193,(R Z4798 u72 72),Z1193,Z1193⟩,⟨(R Z2186 u108 108),Z5646,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,(R Z6724 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z347 u72 72),Z4256,(R Z7797 u108 108),(R Z347 u72 72)⟩,⟨(R Z1409 u92 92),(R (R Z4901 u60 60) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5867 u60 60),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u120 Z3295 120),(R Z6960 u92 92),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z724,Z4431,Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5324 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z6204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3503,Z7175,Z3503,Z3503⟩⟩,⟨⟨Z991,Z4584,Z991,Z991⟩,⟨Z1836,Z5501,Z1836,Z1836⟩,⟨(R u103 Z2827 103),(R Z6536 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3738,(R Z7376 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R Z7516 u92 92),(R u65 Z20 65)⟩,⟨(R u88 Z1028 88),(R Z4683 u60 60),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u38 Z1940 38),Z5535,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6580 u99 99),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4038 u60 60) u72 72),(R Z7706 u92 92),(R u76 Z181 76)⟩,⟨(R u93 Z1287 93),(R Z4824 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,Z5707,Z2244,Z2244⟩,⟨Z3049,Z6840,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z489 76),Z4314,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1485 93),Z5225,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,(R (R Z7008 u64 64) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4474,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5409 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,⟨Z3581,(R Z7245 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7540,(R u1 Z37 1)⟩,⟨Z1091,(R Z4722 u60 60),Z1091,Z1091⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨(R Z2967 u60 60),(R Z6628 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u14 Z258 14),Z4202,(R Z7739 u99 99),(R u14 Z258 14)⟩,⟨Z1332,(R (R Z4846 u60 60) u72 72),Z1332,Z1332⟩,⟨(R u109 Z2317 109),Z5745,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨(R u29 Z1502 29),Z5258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6070,Z2522,Z2522⟩,⟨Z3393,Z7082,Z3393,Z3393⟩⟩,⟨⟨Z927,Z4516,Z927,Z927⟩,⟨(R Z1759 u102 102),Z5438,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,(R Z6416 u99 99),Z2734,Z2734⟩,⟨Z3632,Z7310,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u72 72),(R Z7585 u92 92),(R u65 Z69 65)⟩,⟨Z1148,(R Z4777 u72 72),Z1148,Z1148⟩,⟨Z2152,(R Z5605 u60 60),Z2152,Z2152⟩,⟨Z2990,Z6678,Z2990,Z2990⟩⟩,⟨⟨Z306,Z4235,(R Z7770 u99 99),Z306⟩,⟨Z1370,(R Z4883 u72 72),Z1370,Z1370⟩,⟨(R u45 Z2383 45),(R Z5844 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z6914,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4404,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1553,(R Z5300 u60 60),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6132,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R Z7118 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z962,Z4552,Z962,Z962⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨Z2802,(R (R Z6508 u92 92) u108 108),Z2802,Z2802⟩,⟨Z3715,(R Z7351 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4008 u72 72),(R Z7622 u64 64),(R u65 Z116 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4802 u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2193,Z5653,Z2193,Z2193⟩,⟨Z3028,Z6735,Z3028,Z3028⟩⟩,⟨⟨Z366,Z4270,(R (R Z7802 u64 64) u108 108),Z366⟩,⟨Z1414,Z5203,Z1414,Z1414⟩,⟨(R (R Z2456 u46 46) u64 64),Z5954,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u120 Z3299 120),Z6966,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4446,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5342,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z6214,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3514,Z7202,Z3514,Z3514⟩⟩,⟨⟨Z998,Z4651,Z998,Z998⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨(R u103 Z2833 103),(R Z6544 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3758,(R (R Z7382 u64 64) u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R (R Z7521 u64 64) u92 92),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5540,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u49 Z2895 49),(R Z6596 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z194,(R Z4042 u72 72),(R (R Z7712 u92 92) u108 108),Z194⟩,⟨Z1304,(R Z4828 u72 72),Z1304,Z1304⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5714 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3080,(R Z6848 u99 99),Z3080,Z3080⟩⟩,⟨⟨Z505,Z4322,Z505,Z505⟩,⟨(R u93 Z1489 93),(R Z5232 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6020,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,(R Z7016 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5416 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2672 120),Z6362,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3591,(R Z7256 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7545 u64 64),(R u1 Z41 1)⟩,⟨Z1114,(R Z4727 u60 60),Z1114,Z1114⟩,⟨(R u120 Z2073 120),(R Z5578 u60 60),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2975,(R Z6636 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4207,Z7745,(R u38 (R u14 Z265 14) 38)⟩,⟨Z1353,(R Z4852 u72 72),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z5752,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),Z6888,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4368,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5265 u60 60),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),Z6078,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,Z7087,Z3417,Z3417⟩⟩,⟨⟨Z933,Z4531,Z933,Z933⟩,⟨(R Z1763 u102 102),Z5443,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2752,Z6428,Z2752,Z2752⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u72 72),(R Z7596 u64 64),Z88⟩,⟨Z1167,(R Z4782 u72 72),Z1167,Z1167⟩,⟨(R Z2159 u46 46),(R Z5614 u60 60),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2994,Z6692,Z2994,Z2994⟩⟩,⟨⟨(R Z323 u39 39),(R Z4244 u60 60),(R (R Z7776 u99 99) u108 108),(R Z323 u39 39)⟩,⟨Z1381,(R Z4888 u72 72),Z1381,Z1381⟩,⟨(R u45 Z2395 45),(R Z5851 u60 60),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3259,Z6946,Z3259,Z3259⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4418,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1557 29),Z5305,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R Z6166 u64 64),Z2574,Z2574⟩,⟨Z3467,(R Z7123 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z979,Z4567,Z979,Z979⟩,⟨Z1828,(R Z5491 u60 60),Z1828,Z1828⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6516 u92 92),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,⟨Z3724,(R Z7361 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u72 72),(R (R Z7690 u92 92) u108 108),(R u65 Z128 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4808 u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2209,Z5661,Z2209,Z2209⟩,⟨Z3032,Z6793,Z3032,Z3032⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4288,(R Z7818 u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5208,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5968,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R u120 Z3304 120),(R (R Z6985 u92 92) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 Z758 80),Z4451,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),Z5353,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),Z6228,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,Z7207,Z3525,Z3525⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨(R (R Z1866 u99 99) u108 108),Z5515,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u120 Z2871 120),Z6552,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3763,(R Z7490 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,Z7495,(R u1 Z5 1)⟩,⟨(R u88 Z1016 88),Z4667,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5521,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2877 120),(R Z6566 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z160,(R Z4026 u72 72),(R (R (R Z7698 u92 92) u99 99) u108 108),Z160⟩,⟨(R u29 Z1260 29),(R Z4814 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5690 u60 60),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3038,(R Z6807 u92 92),Z3038,Z3038⟩⟩,⟨⟨Z459,(R Z4302 u60 60),(R (R Z7831 u64 64) u108 108),Z459⟩,⟨(R u29 Z1472 29),Z5215,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2481 80),(R Z5988 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4462,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6252 u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3538,(R Z7216 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3856,(R Z7531 u99 99),(R u65 Z29 65)⟩,⟨Z1065,(R Z4700 u60 60),Z1065,Z1065⟩,⟨(R u103 Z2027 103),(R Z5548 u60 60),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2934 113),(R Z6604 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4191,(R (R Z7726 u64 64) u92 92),(R u65 Z227 65)⟩,⟨Z1321,(R Z4836 u72 72),Z1321,Z1321⟩,⟨(R u45 Z2304 45),Z5736,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6856 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z530,Z4342,Z530,Z530⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6036,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7029,Z3351,Z3351⟩⟩,⟨⟨Z900,(R Z4504 u60 60),Z900,Z900⟩,⟨(R u38 Z1729 38),Z5425,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2688 49),Z6382,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3614,(R Z7265 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R (R Z7551 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R Z4768 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2121 109),Z5586,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R (R Z6652 u64 64) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4216,(R Z7751 u108 108),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1358,(R Z4858 u72 72),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z5776 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3206,(R Z6900 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z548 76),Z4381,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),(R Z5274 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6098 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩,⟨⟨Z943,(R Z4543 u60 60),Z943,Z943⟩,⟨(R Z1791 u39 39),Z5454,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2769,Z6444,Z2769,Z2769⟩,⟨Z3651,(R Z7325 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3997 u72 72),(R Z7605 u108 108),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),(R Z4794 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2183 u108 108),Z5638,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R Z6720 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z344 103),Z4251,(R Z7785 u99 99),(R u103 Z344 103)⟩,⟨Z1406,(R (R Z4895 u60 60) u72 72),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5861 u60 60),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u120 Z3292 120),Z6953,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4426,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1568 29),Z5315,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R Z6190 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R Z7162 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z986,(R Z4579 u60 60),Z986,Z986⟩,⟨Z1833,Z5497,Z1833,Z1833⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z6530 u64 64) u92 92),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,⟨Z3732,(R (R Z7369 u64 64) u99 99),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3797,(R (R Z7513 u92 92) u99 99),(R u1 Z16 1)⟩,⟨(R u88 Z1022 88),Z4675,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u38 Z1934 38),(R Z5529 u60 60),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z6574 u99 99) u108 108),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4030 u72 72),(R (R Z7703 u92 92) u99 99),(R Z166 u12 12)⟩,⟨Z1278,(R Z4820 u72 72),Z1278,Z1278⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5699 u60 60),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3046,(R Z6833 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z478 14),Z4310,Z7846,(R u14 Z478 14)⟩,⟨(R u29 Z1477 29),Z5220,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),Z5998,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3323,(R Z7001 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5400 u60 60),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6272,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3566,(R (R Z7239 u92 92) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7536 u99 99),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4706,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z2041 38),(R Z5569 u60 60),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2953,Z6616,Z2953,Z2953⟩⟩,⟨⟨Z247,Z4196,(R (R Z7734 u99 99) u108 108),Z247⟩,⟨Z1328,(R Z4842 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2314 109),Z5741,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6863 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z535 u12 12),Z4352,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1499 93),Z5248,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z6062,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,(R Z7042 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨Z1753,Z5430,Z1753,Z1753⟩,⟨(R u113 Z2719 113),(R Z6407 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3618,Z7285,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R (R Z7579 u92 92) u99 99),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),(R Z4772 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2146,Z5601,Z2146,Z2146⟩,⟨Z2987,Z6668,Z2987,Z2987⟩⟩,⟨⟨Z302,Z4231,(R Z7758 u64 64),Z302⟩,⟨Z1363,(R (R Z4865 u60 60) u72 72),Z1363,Z1363⟩,⟨(R u109 Z2361 109),(R Z5786 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3233 u64 64),Z6909,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z556,Z4401,Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z5295 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z6108,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7102,Z3456,Z3456⟩⟩,⟨⟨Z954,Z4548,Z954,Z954⟩,⟨Z1821,(R Z5461 u60 60),Z1821,Z1821⟩,⟨Z2778,(R (R Z6498 u92 92) u99 99),Z2778,Z2778⟩,⟨Z3707,(R (R Z7346 u92 92) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4003 u72 72),(R (R Z7617 u64 64) u108 108),(R u1 Z103 1)⟩,⟨Z1200,(R Z4799 u72 72),Z1200,Z1200⟩,⟨Z2187,(R Z5650 u60 60),Z2187,Z2187⟩,⟨(R Z3021 u60 60),Z6725,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z354,Z4258,(R Z7798 u108 108),Z354⟩,⟨(R Z1410 u92 92),(R (R Z4902 u60 60) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5868,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3296,Z6961,Z3296,Z3296⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4442,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z5326,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),(R Z6208 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,(R Z7177 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z992,Z4587,Z992,Z992⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨Z2828,Z6538,Z2828,Z2828⟩,⟨Z3739,(R Z7377 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z7517 u92 92),(R u65 Z21 65)⟩,⟨Z1031,(R Z4684 u60 60),Z1031,Z1031⟩,⟨(R u38 Z1943 38),Z5536,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6582 u99 99),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4039 u60 60) u72 72),(R Z7707 u92 92),(R u76 Z182 76)⟩,⟨(R u93 Z1292 93),(R Z4825 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2247,Z5710,Z2247,Z2247⟩,⟨Z3050,(R Z6841 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z499 76),Z4316,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R Z7009 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2665 120),(R Z6292 u64 64),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3582,(R (R Z7247 u64 64) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z7541,(R u1 Z38 1)⟩,⟨Z1095,(R Z4723 u60 60),Z1095,Z1095⟩,⟨(R u103 Z2061 103),(R Z5574 u60 60),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2968 u60 60),(R Z6630 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u14 Z261 14),Z4203,(R (R Z7740 u64 64) u99 99),(R u14 Z261 14)⟩,⟨Z1341,(R Z4847 u72 72),Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z5746,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6876,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),Z4363,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5261,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),Z6072,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,(R Z7084 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z930,Z4526,Z930,Z930⟩,⟨(R Z1760 u102 102),(R Z5440 u60 60),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u38 Z2742 38),Z6420,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3633,(R Z7311 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u72 72),(R (R Z7587 u64 64) u92 92),(R u65 Z70 65)⟩,⟨Z1160,(R Z4778 u72 72),Z1160,Z1160⟩,⟨Z2156,Z5606,Z2156,Z2156⟩,⟨Z2991,Z6680,Z2991,Z2991⟩⟩,⟨⟨Z308,Z4236,(R Z7773 u99 99),Z308⟩,⟨Z1374,(R Z4884 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2385 45),Z5845,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,(R Z6916 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z593 76),(R Z4410 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1554 29),Z5301,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z6136 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7120 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z967,Z4562,Z967,Z967⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨Z2805,(R Z6510 u92 92),Z2805,Z2805⟩,⟨Z3716,(R (R Z7352 u64 64) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4009 u72 72),Z7625,(R u65 Z117 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4803 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2197,Z5656,Z2197,Z2197⟩,⟨Z3029,(R Z6737 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4274,Z7803,(R (R Z374 u16 16) u24 24)⟩,⟨Z1415,(R Z5205 u60 60),Z1415,Z1415⟩,⟨(R (R Z2457 u16 16) u46 46),Z5956,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u120 Z3301 120),(R Z6970 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4447,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),Z5345,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),Z6216,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3519,(R Z7204 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z999,Z4652,Z999,Z999⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u120 Z2867 120),Z6546,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3759,Z7385,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z7522 u99 99),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),Z4690,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2013 103),Z5541,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2908 49),(R (R Z6598 u64 64) u99 99),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4043 u72 72),(R (R Z7716 u92 92) u108 108),(R u1 Z195 1)⟩,⟨Z1307,(R Z4831 u72 72),Z1307,Z1307⟩,⟨(R (R Z2267 u12 12) u60 60),Z5715,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3083,(R (R Z6849 u99 99) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),Z4326,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5233,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6024,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R Z7017 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z894,Z4495,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2673 120),(R Z6366 u99 99),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3594,(R (R Z7258 u99 99) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7546 u108 108),(R u1 Z42 1)⟩,⟨(R Z1116 u24 24),(R Z4728 u60 60),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2084 45),Z5579,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,(R Z6643 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4208,(R Z7747 u64 64),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1354 u92 92),(R Z4853 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2322 109),Z5769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6890 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4371,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z5266,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2527 49),Z6080,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3418,(R Z7088 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z934,Z4534,Z934,Z934⟩,⟨(R Z1786 u39 39),Z5447,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u38 Z2753 38),Z6430,(R u38 Z2753 38),(R u38 Z2753 38)⟩,⟨Z3644,Z7315,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3991 u72 72),(R Z7597 u99 99),(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),(R Z4783 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2161 u46 46),Z5615,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2995,Z6696,Z2995,Z2995⟩⟩,⟨⟨Z340,Z4246,(R (R Z7779 u99 99) u108 108),Z340⟩,⟨Z1382,(R Z4889 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2398 45),(R Z5854 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3260,(R Z6948 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4419,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5306,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z6168 u64 64),Z2575,Z2575⟩,⟨Z3488,(R (R Z7127 u64 64) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z980,Z4568,Z980,Z980⟩,⟨Z1829,Z5492,Z1829,Z1829⟩,⟨(R u120 Z2817 120),(R Z6518 u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3725,(R Z7362 u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z4022 u72 72),(R Z7691 u92 92),(R Z139 u99 99)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4810 u60 60) u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2210,Z5662,Z2210,Z2210⟩,⟨Z3033,(R Z6795 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u1 Z408 1),Z4289,(R Z7821 u108 108),(R u1 Z408 1)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5209,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u80 Z2470 80),Z5974,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u120 Z3305 120),(R Z6986 u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z760 80),Z4452,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1606,Z5358,Z1606,Z1606⟩,⟨(R Z2626 u99 99),(R Z6232 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3527,(R Z7208 u108 108),Z3527,Z3527⟩⟩,⟨⟨Z1009,(R Z4662 u60 60),Z1009,Z1009⟩,⟨(R (R Z1868 u99 99) u108 108),Z5516,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6556,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,⟨Z3764,Z7491,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,Z7496,(R u1 Z7 1)⟩,⟨Z1018,Z4668,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5522,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2878 120),(R Z6568 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4027 u72 72),(R (R Z7699 u92 92) u99 99),(R Z163 u12 12)⟩,⟨(R u29 Z1261 29),(R Z4815 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5692,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3042,Z6812,Z3042,Z3042⟩⟩,⟨⟨(R u14 Z465 14),Z4306,Z7835,(R u14 Z465 14)⟩,⟨(R u29 Z1473 29),Z5216,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2482 u108 108),Z5990,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3319,(R Z6994 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4463,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5379 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2651 u56 56),Z6256,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3540,(R Z7218 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R (R Z7532 u99 99) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5550,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2942,Z6608,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4192,(R (R Z7729 u64 64) u92 92),(R u65 Z232 65)⟩,⟨Z1322,(R Z4837 u72 72),Z1322,Z1322⟩,⟨(R u45 Z2306 45),Z5737,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6857,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z531,Z4343,Z531,Z531⟩,⟨(R u93 Z1495 93),(R Z5244 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,(R Z7030 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z906,Z4506,Z906,Z906⟩,⟨(R u38 Z1730 38),Z5426,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2694 49),(R Z6398 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3615,(R Z7272 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3919,(R Z7556 u64 64),(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),(R Z4769 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2122 109),Z5587,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2984,Z6654,Z2984,Z2984⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4226,(R Z7752 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1359 u92 92),(R Z4861 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5780 u60 60),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3207,Z6903,Z3207,Z3207⟩⟩,⟨⟨Z550,Z4393,Z550,Z550⟩,⟨(R u93 Z1528 93),Z5275,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6099 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,Z7099,Z3452,Z3452⟩⟩,⟨⟨Z944,(R Z4544 u60 60),Z944,Z944⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R u120 Z2771 120),(R Z6448 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3672,Z7326,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3998 u72 72),Z7606,(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),(R (R Z4796 u60 60) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2184 u108 108),(R Z5644 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,(R Z6722 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u103 Z345 103),Z4252,(R (R Z7786 u64 64) u99 99),(R u103 Z345 103)⟩,⟨(R Z1407 u92 92),(R Z4896 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2420 109),Z5862,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3293,Z6954,Z3293,Z3293⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4427,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1569 29),Z5317,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),(R Z6192 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,Z7165,Z3498,Z3498⟩⟩,⟨⟨Z988,(R Z4580 u60 60),Z988,Z988⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨(R u120 Z2822 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3733,(R Z7370 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7514 u92 92),(R u1 Z18 1)⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨(R u38 Z1936 38),Z5531,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z6575 u99 99) u108 108),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z167 u12 12),(R Z4031 u72 72),(R (R (R Z7704 u64 64) u92 92) u99 99),(R Z167 u12 12)⟩,⟨(R u93 Z1281 93),(R Z4821 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u99 99),Z5700,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3047,(R (R Z6838 u64 64) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z483 u12 12),Z4311,(R Z7848 u64 64),(R Z483 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5221,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2497 49),Z6000,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3324,(R (R Z7002 u99 99) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4470,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5403,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u120 Z2659 120),Z6274,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3572,(R (R Z7241 u92 92) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R (R Z7538 u64 64) u99 99),Z35⟩,⟨(R u93 Z1083 93),Z4707,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z2043 38),Z5570,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2964,Z6620,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z249 14),Z4198,(R Z7735 u99 99),(R u14 Z249 14)⟩,⟨Z1329,(R Z4843 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2315 109),Z5742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6867 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4358 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,Z5253,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6064,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨Z923,Z4511,Z923,Z923⟩,⟨Z1754,Z5432,Z1754,Z1754⟩,⟨(R u113 Z2726 113),(R Z6408 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3619,Z7307,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R (R Z7581 u92 92) u108 108),(R u65 Z67 65)⟩,⟨Z1140,(R Z4773 u72 72),Z1140,Z1140⟩,⟨Z2150,Z5602,Z2150,Z2150⟩,⟨Z2988,(R Z6672 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z303,Z4232,Z7761,Z303⟩,⟨Z1368,(R Z4866 u72 72),Z1368,Z1368⟩,⟨(R (R Z2381 u78 78) u102 102),Z5788,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3234 u64 64),(R Z6910 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z557,Z4402,Z557,Z557⟩,⟨(R u93 Z1535 93),Z5296,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z6120,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩,⟨⟨Z959,Z4550,Z959,Z959⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨(R Z2785 u102 102),(R (R Z6500 u92 92) u99 99),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3708,(R Z7347 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u72 72),Z7619,(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R Z4800 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2188 u108 108),(R Z5651 u60 60),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3023 u60 60),Z6726,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z357,Z4262,(R Z7800 u108 108),Z357⟩,⟨(R Z1411 u92 92),(R Z4903 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2424 109),(R Z5872 u60 60),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3297,Z6963,Z3297,Z3297⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4443,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),Z5335,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),Z6210,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R Z7181 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z993,Z4588,Z993,Z993⟩,⟨Z1838,(R Z5506 u60 60),Z1838,Z1838⟩,⟨(R u103 Z2830 103),Z6540,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3741,(R Z7378 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7519 u92 92),(R u65 Z22 65)⟩,⟨(R u88 Z1034 88),Z4686,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5537,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6584 u99 99),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4040 u60 60) u72 72),(R Z7709 u92 92),(R u76 Z187 76)⟩,⟨(R u93 Z1293 93),(R Z4826 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2253,Z5711,Z2253,Z2253⟩,⟨Z3051,Z6842,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z500 76),Z4318,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5229,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6010,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5411,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2666 120),Z6350,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3585,Z7249,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,Z7543,(R u1 Z39 1)⟩,⟨Z1101,(R Z4724 u60 60),Z1101,Z1101⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5575,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R Z2970 u60 60),(R Z6632 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4204,(R Z7741 u108 108),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1342,(R Z4848 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2319 109),(R Z5750 u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6884,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),Z4366,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5262,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z6074 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7085,Z3397,Z3397⟩⟩,⟨⟨Z931,Z4527,Z931,Z931⟩,⟨(R Z1761 u102 102),Z5441,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2743,(R Z6424 u108 108),Z2743,Z2743⟩,⟨Z3637,Z7312,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u72 72),Z7589,(R u65 Z71 65)⟩,⟨Z1161,(R Z4779 u72 72),Z1161,Z1161⟩,⟨(R Z2157 u46 46),Z5607,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2992,Z6682,Z2992,Z2992⟩⟩,⟨⟨Z314,(R Z4242 u60 60),(R Z7774 u99 99),Z314⟩,⟨Z1376,(R (R Z4886 u60 60) u72 72),Z1376,Z1376⟩,⟨(R u45 Z2386 45),Z5846,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3243,Z6918,Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4414,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1555 29),Z5302,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6138,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R Z7121 u92 92) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z970,Z4563,Z970,Z970⟩,⟨Z1826,(R Z5470 u60 60),Z1826,Z1826⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6512 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3718,Z7354,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4010 u72 72),(R (R Z7688 u92 92) u99 99),(R u65 Z125 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4806 u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2198,Z5658,Z2198,Z2198⟩,⟨Z3030,Z6742,Z3030,Z3030⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4276,Z7810,(R (R Z377 u16 16) u24 24)⟩,⟨Z1418,Z5206,Z1418,Z1418⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5958,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3302,(R Z6982 u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z756 80),Z4449,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),Z5347,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z6220,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,Z7205,Z3521,Z3521⟩⟩,⟨⟨Z1003,Z4654,Z1003,Z1003⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨(R u120 Z2868 120),Z6548,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3761,Z7386,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,Z7523,(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),Z4691,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5544,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2921 113),(R (R Z6599 u64 64) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4046 u72 72),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u1 Z200 1)⟩,⟨Z1309,(R Z4832 u72 72),Z1309,Z1309⟩,⟨(R (R Z2268 u12 12) u60 60),Z5716,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3089,(R Z6850 u99 99),Z3089,Z3089⟩⟩,⟨⟨Z512,Z4329,Z512,Z512⟩,⟨(R u93 Z1491 93),Z5234,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R (R Z7021 u64 64) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z895,Z4496,Z895,Z895⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨Z2674,(R Z6368 u99 99),Z2674,Z2674⟩,⟨Z3595,(R Z7259 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R Z7548 u108 108),(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),Z4730,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),Z5580,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z6644 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4210,(R Z7748 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1355 u92 92),(R Z4854 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5771 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6891,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4374,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5270,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2528 49),Z6082,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,Z7089,Z3427,Z3427⟩⟩,⟨⟨Z936,Z4535,Z936,Z936⟩,⟨(R Z1787 u39 39),Z5449,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u38 Z2754 38),Z6432,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3645,Z7317,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3992 u72 72),(R (R Z7598 u99 99) u108 108),(R u1 Z90 1)⟩,⟨(R Z1170 u24 24),(R Z4786 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,Z5616,Z2170,Z2170⟩,⟨Z2996,(R Z6708 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u103 Z341 103),Z4247,(R (R Z7780 u99 99) u108 108),(R u103 Z341 103)⟩,⟨Z1383,(R (R Z4891 u60 60) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2409 109),Z5855,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3261,(R Z6950 u99 99),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5310 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z6172,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z7130 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z983,Z4570,Z983,Z983⟩,⟨Z1830,Z5493,Z1830,Z1830⟩,⟨(R u120 Z2818 120),(R Z6520 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3726,(R (R Z7363 u99 99) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,(R Z4023 u72 72),(R Z7692 u92 92),Z141⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4811 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2211,Z5667,Z2211,Z2211⟩,⟨Z3034,Z6798,Z3034,Z3034⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R (R Z7822 u64 64) u108 108),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),Z5210,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2471 80),Z5978,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u120 Z3307 120),(R Z6987 u92 92),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z776,(R Z4458 u60 60),Z776,Z776⟩,⟨(R (R Z1627 u16 16) u24 24),Z5368,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2628,Z6238,Z2628,Z2628⟩,⟨Z3531,Z7209,Z3531,Z3531⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4663 u60 60),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5518 u60 60),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u120 Z2874 120),Z6560,(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3767,(R Z7492 u99 99),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29769 ok29769)
