import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s25354 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954846689523949592) (lf 286725) (lf 286725)) (node (lf 999903581552459918) (lf 10604216350) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 882795697320525860) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 7969669061156398088212) (lf 15503777959) (lf 15503777959))) (node (node (lf 684626317392527492) (lf 116553870311491) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421184014633310388236) (lf 98964368621620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101141137) (lf 1130531063107223622) (lf 15101141137) (lf 15101141137)) (node (lf 16577880243) (lf 15972810800) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 819734302119346192) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 135249057988616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077))) (node (node (lf 7896026202252887867526) (lf 6715398554930970476572) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 1071941932995690510) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 130851279847436) (lf 15101304989) (lf 15101304989)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1130512369261789222) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 8560117993903508357140) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 1080963973643862070) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1130534363923857512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 118760544075846) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801155093) (lf 131951059927056) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 137997836484616) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438565960) (lf 9002758780282980319240) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3359023) (lf 1044942872669356080) (lf 3359023) (lf 3359023))) (node (node (lf 10330573028832560988180) (lf 109961632350236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074925) (lf 1044920335634071572) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 7969876222341210996748) (lf 1876131) (lf 1876131)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 94563100622883) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 98967723868206) (lf 7046750245) (lf 7046750245)) (node (lf 15638012103) (lf 138001997414448) (lf 15638012103) (lf 15638012103)) (node (lf 925807) (lf 8560027923010472411158) (lf 925807) (lf 925807))) (node (node (lf 774704907278172292) (lf 6641530507245635469328) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 8265096213702441074752) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 78074452492296) (lf 119311307415701) (lf 119311307415701)) (node (lf 1024113) (lf 135255768875116) (lf 1024113) (lf 1024113))) (node (node (lf 117108525670533) (lf 7379481339386699038744) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1107970729612066824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 977398781112287384) (lf 8707745983091911983112) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178821) (lf 9076689898154307928120) (lf 3178821) (lf 3178821))) (node (node (lf 972878684850667668) (lf 774706002426953758) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516151) (lf 1044920335768289302) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 105558217089088) (lf 11208417415) (lf 11208417415)) (node (lf 7046897673) (lf 116559910174766) (lf 7046897673) (lf 7046897673)) (node (lf 15772246155) (lf 1071957876786708536) (lf 15772246155) (lf 15772246155)) (node (lf 62129856913457) (lf 118758262374436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6420178585566483398790) (lf 8855211853688846254096) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91882494649641645491191824) (lf 13422788680) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12617969311018801217558) (lf 82472499068936) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 8265096191712208519192) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1098963530625744908) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 639588116121894924) (lf 1728667) (lf 1728667)) (node (lf 3457357) (lf 9076843038133824847960) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663780156267462668) (lf 100066161770526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953551032) (lf 13288824902) (lf 12953551032) (lf 12953551032)) (node (lf 7986815079) (lf 1044913185855242254) (lf 7986815079) (lf 7986815079)) (lf 878301992559493136)))) (node (node (node (node (lf 1204357) (lf 83571205759000) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 783720901484331052) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1130531060825522212) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 118757188632596) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609030) (lf 8322121795) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 117659824472116) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034024080) (lf 1130537660177088582) (lf 15034024080) (lf 15034024080)) (node (lf 68727329300533) (lf 108863999754296) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 79724123619464) (lf 8265006115321614434320) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 1130480481410842632) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 7305649318299359805448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440927) (lf 8781623047872106397734) (lf 3440927) (lf 3440927))) (node (node (lf 13745439023113) (lf 810733699934355484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 10403086356) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 738667307924226060) (lf 14967038111) (lf 14967038111)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 819741998096760862) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080958476085723180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1130531060959739942) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722466349) (lf 9003083046053221351444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017446539126980612) (lf 1335420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 954863184882860086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610181) (lf 1071986464089030764) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 134153707094086) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190675) (lf 7084252369413516525592) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 972852292208689160) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391797) (lf 1062958370958917680) (lf 3391797) (lf 3391797))) (node (node (lf 84122774184073) (lf 1080949679992700956) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 10403102742) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 8560262104693537964044) (lf 1892515) (lf 1892515)) (lf 3309933))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 3825524745) (lf 100067235512366) (lf 3825524745) (lf 3825524745)) (node (lf 14564270277) (lf 138004279394352) (lf 14564270277) (lf 14564270277)) (node (lf 132507192090799) (lf 7969822184643240591382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973575) (lf 85771570872336) (lf 1140973575) (lf 1140973575)) (node (lf 3288719377) (lf 8855401031261475225664) (lf 3288719377) (lf 3288719377)) (node (lf 8117540287063797563540) (lf 6789041405042750504968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925761) (lf 6789149506826970382372) (lf 925761) (lf 925761))) (node (node (lf 7822230220957885309074) (lf 8264952076524132401176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 10403020812) (lf 1515577) (lf 1515577)) (node (lf 1558296054108602394) (lf 8781541966586139164680) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293509) (lf 8560181070686570725444) (lf 3293509) (lf 3293509))) (node (node (lf 1269787) (lf 7379481342685233922078) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 1130537656955863062) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 6125057700878335901710) (lf 16443580645) (lf 16443580645)) (lf 3506557))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 1008901982364893230) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 1130512371275055172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194609) (lf 11140464678) (lf 7584194609) (lf 7584194609))) (node (node (lf 783713206245908614) (lf 6715398548333900709904) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388627) (lf 14362001484) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 8559964864919107715080) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 8560262117887677497380) (lf 3293453) (lf 3293453))) (node (node (lf 118208171548823) (lf 123155503644696) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532897460) (lf 747682759824424974) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 8559928838321111941132) (lf 1810525) (lf 1810525)) (lf 3408207)) (node (node (lf 990878240020267148) (lf 105563719991326) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 16846225512) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 7969876223440722624526) (lf 7449927719) (lf 7449927719)) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 900805692213452828) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1107975678689460260) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957033582792) (lf 135249863294996) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 12080611380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 1130531064315183192) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615636) (lf 135252279214136) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1130484879457419272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603545) (lf 9002749773083725561864) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309861) (lf 9076897053841562697766) (lf 3309861) (lf 3309861))) (node (node (lf 48929945346057) (lf 819740899189112860) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 747682760227078164) (lf 2056371) (lf 2056371)) (node (lf 15101305049) (lf 747674507178983436) (lf 15101305049) (lf 15101305049)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 8265105209906579554348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1098969578946330662) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 118757322850326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720901) (lf 6346364587667236257808) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458746023) (lf 1008906380411404342) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 5239505895649074839560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 130856380121176) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283283) (lf 6346391613663047041048) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 1130522262853320712) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 1098953083654111240) (lf 123709622509721) (lf 123709622509721)) (node (lf 3424567) (lf 1071975465952673840) (lf 3424567) (lf 3424567))) (node (node (lf 119307280507017) (lf 116558702215196) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 1130494776001740822) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 9076473702282449567758) (lf 1990851) (lf 1990851)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 900818886352986164) (lf 4765048839) (lf 4765048839)) (node (lf 3288637449) (lf 8855301942174068244526) (lf 3288637449) (lf 3288637449)) (node (lf 119310502109321) (lf 138004682096688) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436268718) (lf 9076770944255903072278) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3154370575) (lf 711647911062257680) (lf 3154370575) (lf 3154370575)) (node (lf 4362477613) (lf 12885917760) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834291348) (lf 8559928836122088685576) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 8707610890496253411364) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 85221546786828) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 9076770936559321677832) (lf 2056413) (lf 2056413)) (node (lf 3260743) (lf 9003083072441500418116) (lf 3260743) (lf 3260743))) (node (node (lf 1302683) (lf 8855220868584682405918) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 11141341222) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 747675606690611214) (lf 15906676933) (lf 15906676933)) (lf 3473791))) (node (node (node (lf 4899151881) (lf 107215269625920) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 7822284277342989189172) (lf 1417261) (lf 1417261)) (node (lf 7449665551) (lf 1130531062973005892) (lf 7449665551) (lf 7449665551)) (node (lf 16175194345) (lf 130853024677926) (lf 16175194345) (lf 16175194345))) (node (node (lf 26939175854093) (lf 7822203192758487072784) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 1015884) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 101164197019656) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522833) (lf 9003056033251550101540) (lf 3522833) (lf 3522833))) (node (node (lf 100615985488019) (lf 7084261378811794538524) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 828747553117241358) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 90169349013516) (lf 6510321693) (lf 6510321693)) (lf 3375445)) (node (node (lf 1302559) (lf 1080950779504328734) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 16846323828) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8560262105793049591822) (lf 16577798375) (lf 16577798375)) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 1080949679992627228) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 864785691555921964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 1130504672680280102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 1098959680723877908) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 14362894422) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 1130538760896692312) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 129755526299716) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 79173159321616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 738675560167014408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391789) (lf 1062950674377408560) (lf 3391789) (lf 3391789))) (node (node (lf 48932092846101) (lf 8855301932278463594524) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 1130511268542185492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1062926485121531916) (lf 1892581) (lf 1892581)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 107212987924510) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1008900882853265452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 138001057775664) (lf 13490512069) (lf 13490512069)) (node (lf 131957302050988) (lf 134150485868566) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 6346382602072256233604) (lf 83572547584016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 954868679756578880) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 7231754255613330292744) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566573) (lf 130857453863016) (lf 8389566573) (lf 8389566573))) (node (node (lf 99516071190661) (lf 6420241640352802766872) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 1130533257969762312) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307448473) (lf 8707691939896383438856) (lf 119311307448473) (lf 119311307448473)) (node (lf 3506491) (lf 1099009158747635760) (lf 3506491) (lf 3506491))) (node (node (lf 119309428007061) (lf 131951865233436) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 1130511268676403222) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 107761669537806) (lf 7315726437) (lf 7315726437)) (lf 3277175))) (node (node (node (lf 13355786375) (lf 900819985864613942) (lf 13355786375) (lf 13355786375)) (node (lf 7046733833) (lf 109962840309806) (lf 7046733833) (lf 7046733833)) (node (lf 15638012041) (lf 1130511270958104632) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946281) (lf 91270471270436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 6641602564839673528336) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695672337) (lf 116561655005256) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 6789068426640514777096) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 972867685371478052) (lf 3326211) (lf 3326211))) (node (node (lf 30238650327059) (lf 7822320290746845429784) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 1130512367516958732) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 9003083039456151584776) (lf 2056415) (lf 2056415)) (node (lf 3457353) (lf 8707908146763358076998) (lf 3457353) (lf 3457353))) (node (node (lf 10478020865789331144716) (lf 7084369466302363254814) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 12349300792) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 828740400520232974) (lf 15369543845) (lf 15369543845)) (lf 711647910458277904))) (node (node (node (lf 110511187370119) (lf 1080973874818842696) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 183625824419854) (lf 1130538759554515012) (lf 183625824419854) (lf 183625824419854)) (node (lf 7986913395) (lf 13288128560) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224988445433233416) (lf 783705508321542160) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 14228095060) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 127552476479496) (lf 135804116164759) (lf 135804116164759)) (node (lf 3375389) (lf 972868784883105830) (lf 3375389) (lf 3375389))) (node (node (lf 118209782210711) (lf 6420241642551826022428) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 972862741193359374) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369933) (lf 108861046964236) (lf 8389369933) (lf 8389369933)) (lf 3408215)) (node (node (lf 10551816850382935736334) (lf 8855401012569777553438) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681079912863791333380) (lf 90170355744804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 9076870019049658892302) (lf 16040911047) (lf 16040911047)) (lf 810731500307120152))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080947480969371672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 7084333445201925619756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 891802896575283236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 9932505108) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 131948912148547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 8265096207105371308084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174882961) (lf 1130533262130511942) (lf 16174882961) (lf 16174882961)) (node (lf 16309182643) (lf 16375513136) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 7822239221555506102288) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 15033401440) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 6125057697579801018376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522845) (lf 9002839861568947552294) (lf 3522845) (lf 3522845))) (node (node (lf 7896026205551489900678) (lf 783712102170083356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 1130534357884059662) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 134149814779916) (lf 14832803997) (lf 14832803997)) (lf 3277145))) (node (node (node (lf 1089541) (lf 878296495940796446) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 954857684640301100) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 972868789379727398) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 9002983966861419020308) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143965709) (lf 16107044931) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060943) (lf 12214435894) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1130537662458789992) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 127556637229126) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1080943083728535568) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 828747552714588168) (lf 65424633159703) (lf 65424633159703)) (node (lf 103971162662587912732344344) (lf 828737101985349640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3457327) (lf 1071964470836232240) (lf 3457327) (lf 3457327))) (node (node (lf 84628054252196339615170568) (lf 954848888547278876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 8560172032700990390284) (lf 1925351) (lf 1925351)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 94568939356204) (lf 13221798021) (lf 13221798021)) (node (lf 3825606695) (lf 819750794793762862) (lf 3825606695) (lf 3825606695)) (node (lf 13490512009) (lf 118757658394672) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 747680004737122326) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523460) (lf 702640711807500304) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189365777) (lf 8855392024062220468288) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771093) (lf 6051171642093026263048) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024097) (lf 135255903092846) (lf 1024097) (lf 1024097))) (node (node (lf 117110136348821) (lf 95667712540696) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 1130538755527983112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627771322520) (lf 7969885227341442498568) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3195205) (lf 9076770962947600744504) (lf 3195205) (lf 3195205))) (node (node (lf 7969822186296669536392) (lf 8264916051025648255006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228243487) (lf 1130531059885998102) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 107215269232704) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 8855401021365870575662) (lf 3154485291) (lf 3154485291)) (node (lf 128656485138570) (lf 1130537659237564472) (lf 128656485138570) (lf 128656485138570)) (node (lf 7584210993) (lf 127554355527716) (lf 7584210993) (lf 7584210993))) (node (node (lf 711647915559436422) (lf 94567664025616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 14227767372) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 6789077433839769534472) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 698140415144149006) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 7231763265011608305676) (lf 2056395) (lf 2056395)) (node (lf 3490125) (lf 9076897081329353392216) (lf 3490125) (lf 3490125))) (node (node (lf 103914386137229) (lf 819742001921966110) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 16845946950) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 8560117990604973473806) (lf 7047274567) (lf 7047274567)) (lf 878307490117713936)))) (node (node (node (node (lf 1335429) (lf 711654507528044572) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 810742496027377708) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 1062939682415673380) (lf 5839069255) (lf 5839069255)) (node (lf 131957033582820) (lf 127553281785876) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 900803498022609028) (lf 13087244364) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460010125) (lf 123157382692916) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107765904) (lf 1107994370387132486) (lf 16107765904) (lf 16107765904)) (node (lf 68727329169461) (lf 118759604551736) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 105562780467216) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 698136016694919176) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 7969732104954111623176) (lf 1777753) (lf 1777753)) (node (lf 3473695) (lf 8707908129171172032550) (lf 3473695) (lf 3473695))) (node (node (lf 31337759301653) (lf 8264952078723155656732) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 16845537300) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 7305649320498383061004) (lf 1843297) (lf 1843297)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 900806791725080606) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 11543347244) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1062940781927301158) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429645) (lf 10066722838) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86321394720907) (lf 1015875) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 8265105215404137693238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 1130534364192292972) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259798) (lf 135253218738246) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108257235091) (lf 8264843990133075312664) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957927) (lf 891797947497889800) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 1044909887320358920) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424565) (lf 1071965570347876400) (lf 3424565) (lf 3424565))) (node (node (lf 101715094462613) (lf 10469605404) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 16845553686) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 11543273516) (lf 4764803079) (lf 4764803079)) (node (lf 7046897703) (lf 864786791067549742) (lf 7046897703) (lf 7046897703)) (node (lf 15638012101) (lf 129752774836272) (lf 15638012101) (lf 15638012101)) (node (lf 132507192058031) (lf 9076626829067826954262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703087) (lf 117660629778496) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406036) (lf 7231763262812585050120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 794689) (lf 7305658340891777351716) (lf 794689) (lf 794689))) (node (node (lf 7822230218758660702340) (lf 98966247473176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 16845471756) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 9076689871766028861448) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 8560262135479863541828) (lf 3342661) (lf 3342661))) (node (node (lf 237595) (lf 783713201681711134) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 1107970730551590934) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 738668407435853838) (lf 15638241477) (lf 15638241477)) (lf 3539325))) (node (node (node (lf 1677860873) (lf 12885450816) (lf 1677860873) (lf 1677860873)) (node (lf 15772000427) (lf 131953073193006) (lf 15772000427) (lf 15772000427)) (node (lf 12249124496039062568972) (lf 972885282054144068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584161841) (lf 101166210285606) (lf 7584161841) (lf 7584161841))) (node (node (lf 783713206178758790) (lf 7084333429808762830864) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 15033172044) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 90169080578056) (lf 122610110881991) (lf 122610110881991)) (node (lf 3375377) (lf 8707836070477622345764) (lf 3375377) (lf 3375377))) (node (node (lf 100615582834823) (lf 131951596797976) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857240) (lf 1130494775464869902) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321749) (lf 81373255860236) (lf 6510321749) (lf 6510321749)) (lf 3457359)) (node (node (lf 990895282651873428) (lf 864777998195752990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 15838961772) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 8560172033800502018062) (lf 7986798663) (lf 7986798663)) (lf 1080943082922860560)))) (node (node (node (node (lf 1335431) (lf 900827138327379996) (lf 1335431) (lf 1335431)) (node (lf 3557138469) (lf 8855247897879028072492) (lf 3557138469) (lf 3557138469)) (node (lf 127008023044231) (lf 91269867372582) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033566408) (lf 9002758786880050085908) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476770955) (lf 116556554731587) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 7379562420672666271798) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839151123) (lf 1130533263338471512) (lf 5839151123) (lf 5839151123)) (node (lf 134706416615604) (lf 108864805060676) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161191059) (lf 1008885487811264528) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1130485978969063432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 747672308155727880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 882806686598234160) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846103) (lf 8264961085922410414108) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 85222083657748) (lf 1400987) (lf 1400987)) (node (lf 123709958095064) (lf 891789696731316236) (lf 123709958095064) (lf 123709958095064)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 117659287601196) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 1130537658029604902) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823917) (lf 127553416003606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 6420151563962208682000) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 131953610063926) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 5460866824533992112136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805122822326) (lf 134154915053656) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 86321931657349) (lf 8264852997332330070040) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 1044920334828765192) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 7305739390291907379208) (lf 119311441666201) (lf 119311441666201)) (node (lf 3359035) (lf 1062977062656868400) (lf 3359035) (lf 3359035))) (node (node (lf 119309428007063) (lf 954848891231698972) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058221) (lf 85222217875478) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 91268994875406) (lf 1990819) (lf 1990819)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 954862082686738484) (lf 9597689991) (lf 9597689991)) (node (lf 7046832165) (lf 105564793733166) (lf 7046832165) (lf 7046832165)) (node (lf 128106595131529) (lf 138005084799024) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957436235950) (lf 9076843001849941131286) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 87420906365067) (lf 86871082516496) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 1080973869248512072) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 8781289765007005958152) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 819738703387082776) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 828747552983023628) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 8707908112678497615880) (lf 1810587) (lf 1810587)) (node (lf 3293511) (lf 8560262136579375169606) (lf 3293511) (lf 3293511))) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 16845684774) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 7969741115451901263886) (lf 15906676901) (lf 15906676901)) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 109956263641155) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 8265006135112823734324) (lf 26941055131685) (lf 26941055131685)) (node (lf 183625824419910) (lf 1130533261996294212) (lf 183625824419910) (lf 183625824419910)) (node (lf 16175177961) (lf 135251071254566) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854089) (lf 8264925050528321617936) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 117661971955796) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 107761266884616) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277077) (lf 9076897052742051069988) (lf 3277077) (lf 3277077))) (node (node (lf 118208171532435) (lf 711654508132024348) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 882790748645785614) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 91268860657676) (lf 6241820749) (lf 6241820749)) (lf 3424597)) (node (node (lf 1288046537603203086) (lf 10603823134) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1613893) (lf 16510050422) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8781623034677966864398) (lf 15638257863) (lf 15638257863)) (lf 79173159247888)))) (node (node (node (node (lf 1597579) (lf 10469531676) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 105564659515436) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 882796796832153638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763625100) (lf 954863182198439990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1062977065811017832) (lf 14295916691) (lf 14295916691)) (node (lf 134705476960436) (lf 130855037943876) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 747682759421771784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 7969741112153366380552) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457325) (lf 1107986671322202160) (lf 3457325) (lf 3457325))) (node (node (lf 48932092846089) (lf 105563585773596) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1130512368053829652) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1098955282677366796) (lf 1925349) (lf 1925349)) (lf 3195235))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 11074117765) (lf 11074117765)) (node (lf 3288653861) (lf 131952938975276) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 107762541953072) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 135249997512726) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 702640716170477700) (lf 684626316519211024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1008911876090331200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 7305541231908302716936) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088509751603462204) (lf 134155988795496) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117108257235077) (lf 8264916047727113371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 1071941932593037320) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 7305793433487435923464) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 1080949680798302236) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 891797948437413910) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 108861181181966) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (node (lf 3825606665) (lf 1080959575597350958) (lf 3825606665) (lf 3825606665)) (node (lf 128107668906121) (lf 1130512370469748792) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211053) (lf 11006246948) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938927759) (lf 7084324422609508073488) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477585) (lf 123158724870216) (lf 4362477585) (lf 4362477585)) (node (lf 65426781003799) (lf 7969660047360073564168) (lf 65426781003799) (lf 65426781003799)) (node (lf 3449251) (lf 1044925280483147812) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 1044920335097200652) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 9076897037348888281096) (lf 1826971) (lf 1826971)) (node (lf 3375437) (lf 9076843028238220197958) (lf 3375437) (lf 3375437))) (node (node (lf 10478164980977407000588) (lf 819741998700740638) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304824) (lf 16845832248) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 882783596853985294) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 878288798419763216))) (node (node (node (lf 84122371432581) (lf 13422362691) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 1008905279020564532) (lf 59926403915789) (lf 59926403915789)) (node (lf 183625824387086) (lf 972886381565771846) (lf 183625824387086) (lf 183625824387086)) (node (lf 16577896691) (lf 14496235568) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225005488064806924) (lf 810727102864588816) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93089501971846011145191444) (lf 123159664394326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 129751499767816) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 1044926379994775590) (lf 3391773) (lf 3391773))) (node (node (lf 6715326495144419672198) (lf 774704902915325980) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1044920335231418382) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 118756651761676) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 855771350710796430) (lf 117658348077086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 137999715532836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 9076897040647423164430) (lf 16040911015) (lf 16040911015)) (lf 819738699561877528))))) (node (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 783720898263105580) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 972867689868099620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161865) (lf 101165002326036) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 1335372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 116560312827956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16175079569) (lf 1071965573368102982) (lf 16175079569) (lf 16175079569)) (node (lf 9224480056519836713138) (lf 16509747248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 100065222246416) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 16107143280) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 738665108900970504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359007) (lf 8560181054193896308774) (lf 3359007) (lf 3359007))) (node (node (lf 7896026205551422750854) (lf 95667980976156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1107970730014720014) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 135249326424076) (lf 15101321431) (lf 15101321431)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 783715955963707422) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 963864884029259820) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1130522264866586662) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 9003056024455457079316) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 16107724912) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 100063880249398) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1130538761970434152) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 129755660517446) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 9664692240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 1130504670667014152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691760790363645214744) (lf 882780298319101960) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522863) (lf 972886377069330480) (lf 3522863) (lf 3522863))) (node (node (lf 10330573028832560988168) (lf 963856087936237596) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107765) (lf 1098963531162615828) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 7969885229540465754124) (lf 1990887) (lf 1990887)) (lf 3309929))) (node (node (node (lf 7231862348606289805445) (lf 107213927055404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288653833) (lf 7896026214343152943150) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906183) (lf 138003205521456) (lf 128107668906183) (lf 128107668906183)) (node (lf 909419) (lf 828744798566744086) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 7822122127965194256400) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 116561118134336) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330671253) (lf 6124958618387998687240) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024065) (lf 135256305746036) (lf 1024065) (lf 1024065))) (node (node (lf 6641530511650192507012) (lf 783709906368053272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 698136016963354636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 8560181037701221892104) (lf 761931) (lf 761931)) (node (lf 3227973) (lf 9076897063737167347768) (lf 3227973) (lf 3227973))) (node (node (lf 972878684850667656) (lf 6715398556030482104350) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516143) (lf 1071941933532561430) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 134149948997646) (lf 6778560549) (lf 6778560549)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 1080969471201902627) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 117659421818926) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194665) (lf 129753378816036) (lf 7584194665) (lf 7584194665))) (node (node (lf 783705509597364358) (lf 774698309066784784) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 116556554731596) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 7231799291609604079624) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301511) (lf 8265105198911463276568) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 10403037198) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 7305550241306580729868) (lf 1663131) (lf 1663131)) (node (lf 3539277) (lf 9076897093423981297774) (lf 3539277) (lf 3539277))) (node (node (lf 121506572181645) (lf 8265006123018195828766) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 14496784472) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8781478919489890746382) (lf 7047274535) (lf 7047274535)) (lf 900799095143686160)))) (node (node (node (node (lf 1597573) (lf 774704902311346204) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 7822230229749414133804) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1071946881670430756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 129752305074196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 14228414548) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 131953475846196) (lf 130304812884133) (lf 130304812884133)) (node (lf 16107962512) (lf 1130538759688732742) (lf 16107962512) (lf 16107962512)) (node (lf 13724936101522781798484) (lf 127555697705016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 864770301614358544) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 1130481580922486792) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 8560027915313891016712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490079) (lf 9003056034351061729318) (lf 3490079) (lf 3490079))) (node (node (lf 48929945346069) (lf 98966515908636) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 738675560972320788) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 7969732107153134878732) (lf 193520556802136) (lf 193520556802136)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 86866519416862) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 94566322110508) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 1071947981182058534) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 101165136543766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 1597564) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 8855401025763917086774) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 1130537662727225452) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259766) (lf 127557845188696) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516339626131) (lf 85772107743256) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 1130512367248523272) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 1062924286098276360) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506485) (lf 1044953867785797680) (lf 3506485) (lf 3506485))) (node (node (lf 119307280507029) (lf 85770229088284) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 738675561106538518) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 8707908114877520871436) (lf 1925315) (lf 1925315)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 7046750217) (lf 7822284274044454305838) (lf 7046750217) (lf 7046750217)) (node (lf 13490495625) (lf 138004547862576) (lf 13490495625) (lf 13490495625)) (node (lf 131957436268774) (lf 8560181045397803286550) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 2080514063) (lf 6715326490739862650896) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 123158187999296) (lf 35737416622097) (lf 35737416622097)) (node (lf 9002984002601856041108) (lf 7305550239107557474312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389533761) (lf 7969741127546529169444) (lf 8389533761) (lf 8389533761))) (node (node (lf 7822230220957683957892) (lf 810731504132325400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 738675560435449868) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 8560262102494514708488) (lf 1810643) (lf 1810643)) (node (lf 3162439) (lf 8707908145663846449220) (lf 3162439) (lf 3162439))) (node (node (lf 253979) (lf 7895990176750040891422) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1130538756467507222) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 6789140487533087719438) (lf 15638241445) (lf 15638241445)) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452171) (lf 11677958190) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 1130522266879852612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107241) (lf 108862791794726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 7379481334988652527632) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 123153624596556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881943) (lf 91268592222216) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408145) (lf 9002983975657512042532) (lf 3408145) (lf 3408145))) (node (node (lf 118207768879239) (lf 10201563160) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897432) (lf 85221681004558) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 666609713886167052) (lf 6510321741) (lf 6510321741)) (lf 3539279)) (node (node (lf 990895282651873420) (lf 8855337962174994251806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 15973179502) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 7969885230639977381902) (lf 6912794663) (lf 6912794663)) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 85767007789084) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 810742499248603180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575462789314) (lf 137999849750566) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 828743699055116308) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 116561319788628) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 8265006136212335362102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438002440724053245970) (lf 1130534362850115672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134706416484532) (lf 118760409858116) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 12013723795) (lf 1080943082922934288) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 10402988040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348761) (lf 6789149491433807593480) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326247) (lf 972878680487821360) (lf 3326247) (lf 3326247))) (node (node (lf 31337759285257) (lf 864776895462899740) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 137998641790996) (lf 2056363) (lf 2056363)) (node (lf 942183) (lf 972854491231944716) (lf 942183) (lf 942183)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 963864886579478572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098123534404) (lf 1130538757541249062) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131957302051044) (lf 129752439291926) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 95118293082253) (lf 6641512492847125954576) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 12214829110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 76974940848136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 135254426697816) (lf 2056435) (lf 2056435))) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 1130531058946473992) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 7969822176946659196936) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391803) (lf 1071984262045827120) (lf 3391803) (lf 3391803))) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 137998776008726) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 9529851918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (node (lf 3825508361) (lf 864786794288775214) (lf 3825508361) (lf 3825508361)) (node (lf 15638143177) (lf 138005219033136) (lf 15638143177) (lf 15638143177)) (node (lf 131407344877742) (lf 9076870023447705403414) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387275) (lf 711647914283483152) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703085) (lf 13422395464) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254343) (lf 5534689829625983565832) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260675) (lf 828752495148138532) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 7822284261949826400280) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 882790748511567884) (lf 3825655833) (lf 3825655833)) (node (lf 1827027) (lf 9003056017858387312648) (lf 1827027) (lf 1827027)) (node (lf 3375433) (lf 8707836089169320017990) (lf 3375433) (lf 3375433))) (node (node (lf 1269899) (lf 8264952079822667284510) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1269808) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8560036925811680657422) (lf 16443547845) (lf 16443547845)) (lf 684626312694005776))) (node (node (node (lf 84122371432583) (lf 109964249628744) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 183623408467982) (lf 1130534361507938372) (lf 183623408467982) (lf 183623408467982)) (node (lf 132507124990184) (lf 12348489776) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26939175837705) (lf 8855220860888101011472) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 123159530176596) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326231) (lf 828753594659766310) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488007) (lf 8264852999531353325596) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 891797947900542990) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 9395634188) (lf 8389369941) (lf 8389369941)) (lf 3473749)) (node (node (lf 1288063580369010710) (lf 116558836432926) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 46734412161093) (lf 16846340214) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 8781695092272004923406) (lf 15638257831) (lf 15638257831)) (lf 107212048400400)))) (node (node (node (node (lf 1335443) (lf 85770229014556) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 864785694777147436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 1130511269750145062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 7305739396888977145876) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 963870381587398710) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1130533264412213352) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 117657408552976) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1130494775062216712) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 8560036922513145774088) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506477) (lf 891820483057057840) (lf 3506477) (lf 3506477))) (node (node (lf 10330428896601853558792) (lf 864776898684125212) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 972862741596012564) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1107962482066325516) (lf 1990885) (lf 1990885)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 878297596391964716) (lf 13221601413) (lf 13221601413)) (node (lf 3825524773) (lf 11543740460) (lf 3825524773) (lf 3825524773)) (node (lf 110514274869385) (lf 138001863180336) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957302001836) (lf 6125057705276382412822) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 774698310208405636) (lf 5829873768000938803216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 12885524544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237781) (lf 7969624018563054534664) (lf 121510599237781) (lf 121510599237781)) (node (lf 974959) (lf 135255500439656) (lf 974959) (lf 974959))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 1130534357481406472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265118743802991411352) (lf 7969876220142187741192) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3375425) (lf 7969885253729721565240) (lf 3375425) (lf 3375425))) (node (node (lf 828746454143238280) (lf 10469998620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 1130512368188047382) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 118756785979406) (lf 7047258181) (lf 7047258181)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 7046897713) (lf 11677564974) (lf 7046897713) (lf 7046897713)) (node (lf 8560262138234951729288) (lf 1130522266074546232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946225) (lf 101166076067876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911371) (lf 774698305845559312) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 131954818023496) (lf 7583703057) (lf 7583703057)) (node (lf 65426780905495) (lf 8559955857719852957704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 1062939679261065252) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546404981246148614) (lf 10201169944) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 1130531059214909452) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 78074720927756) (lf 1728715) (lf 1728715)) (node (lf 3391821) (lf 9076897071433748742214) (lf 3391821) (lf 3391821))) (node (node (lf 10478164998020038606868) (lf 8264961087021922041886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953567420) (lf 13154607172) (lf 12953567420) (lf 12953567420)) (node (lf 1892455) (lf 891790796242944014) (lf 1892455) (lf 1892455)) (lf 774698305241579536))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (node (lf 90671650296583557193433100) (lf 1080962874132234292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1504262753647902734) (lf 1130522267014070342) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662547) (lf 15570108464) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225005488064806920) (lf 7822230214356251344912) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93091568025198314593337380) (lf 131955757547606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 130851011411976) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440925) (lf 1098969576328527910) (lf 3440925) (lf 3440925))) (node (node (lf 7895918115861830975622) (lf 7895981168451274506268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1130531059349127182) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 127552744914956) (lf 8389369885) (lf 8389369885)) (lf 3539287)) (node (node (lf 999886538786652302) (lf 123155906297886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943859833552900) (lf 828752501791981604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 82473304375316) (lf 16577781959) (lf 16577781959)) (lf 900803493190197272))))) (node (node (node (node (node (lf 1138821) (lf 10201096216) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 8264925065921484406828) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1044925283906158628) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040712) (lf 107762072190996) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900803497552822404) (lf 622659) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238059478307602444) (lf 954862085371232308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16107962568) (lf 1130534361642156102) (lf 16107962568) (lf 16107962568)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 7822284257551779889168) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 698134917183275016) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 6789140484234552836104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408159) (lf 8560262118987189125158) (lf 3408159) (lf 3408159))) (node (node (lf 1253401) (lf 7084360458003596869660) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1130538755930636302) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 6125057699778824273932) (lf 15101321375) (lf 15101321375)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 810734798842003486) (lf 4630585349) (lf 4630585349)) (node (lf 3691372583) (lf 1008900880974053420) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 1044926383417786406) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 8781713109969049321492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 131954482577520) (lf 42334217805837) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 116560447045686) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158293) (lf 1071986461069115419) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 130855172161606) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86321931657363) (lf 6346382606463792283672) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 882790748243132424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210304249880) (lf 891787497708060680) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326257) (lf 1044943972181000240) (lf 3326257) (lf 3326257))) (node (node (lf 10330573028832560971784) (lf 1008892084881031196) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094009373) (lf 1130537656821645332) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 8707754992490189996044) (lf 1892547) (lf 1892547)) (lf 3178861))) (node (node (node (lf 1105927) (lf 1080971124496269356) (lf 1105927) (lf 1105927)) (node (lf 7046832167) (lf 8264961095818015064110) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 127553751547952) (lf 128106595147913) (lf 128106595147913)) (node (lf 909359) (lf 7305739397988488773654) (lf 909359) (lf 909359))) (node (node (lf 1140973579) (lf 8264843985735028801552) (lf 1140973579) (lf 1140973579)) (node (lf 4362477615) (lf 954868682440998976) (lf 4362477615) (lf 4362477615)) (node (lf 9003002018649834406084) (lf 639585917098639368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 925793) (lf 747687701318516772) (lf 925793) (lf 925793))) (node (node (lf 7822122132367603810436) (lf 7084360455804573614104) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 698139315498287116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 8707754990291166740488) (lf 680011) (lf 680011)) (node (lf 3260741) (lf 7969885260326791331908) (lf 3260741) (lf 3260741))) (node (node (lf 972878684850651272) (lf 7084333437505344225310) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516127) (lf 1130534358420930582) (lf 516127) (lf 516127)) (node (lf 15906709733) (lf 135249460641806) (lf 15906709733) (lf 15906709733)) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 1080969471201927232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 123156980039726) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 891820488761327684) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695729) (lf 135250937036836) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783713206245908618) (lf 6641611572038928285712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 1080981565829988428) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 7969669054559328321544) (lf 135804250415315) (lf 135804250415315)) (node (lf 3244301) (lf 8707755005684329529380) (lf 3244301) (lf 3244301))) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 16845488142) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 7969633027961332547596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359055)) (node (node (lf 846763051944411276) (lf 8855301933377975222302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 15570526312) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 7305793436785970806798) (lf 7449927751) (lf 7449927751)) (lf 954842291477438480)))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7896017206044386557996) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 1130537657895387172) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 134150351650836) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033271307) (lf 14227767363) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 1080962874937835572) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1044953871208480856) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 129754720993336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10134659219) (lf 7822320286348798918672) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 698139315229851656) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 8707601867903835865096) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522847) (lf 9003083055948826001446) (lf 3522847) (lf 3522847))) (node (node (lf 31337759301641) (lf 810733703155580956) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 1130493676355878932) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 8560027917512914272268) (lf 15101321433) (lf 15101321433)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1080950779504255006) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 116559775957036) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166948361) (lf 1130534359494672422) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016382146554406048989228) (lf 108861718052886) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049483) (lf 5756068777307456864272) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 123157516910646) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1130538762775740532) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 129756868477016) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 117108525670547) (lf 702645113075236888) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 972862740790706184) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1071931485487235080) (lf 123709622509769) (lf 123709622509769)) (node (lf 3359031) (lf 1062968266563715120) (lf 3359031) (lf 3359031))) (node (node (lf 101715094462601) (lf 8265096193911231774748) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 747682760361295894) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 675618012652552206) (lf 1925283) (lf 1925283)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 3825606693) (lf 8265006131814288850990) (lf 3825606693) (lf 3825606693)) (node (lf 128107668906181) (lf 130852286480432) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080995317913796782) (lf 8560262110191096102934) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3154255887) (lf 7084261372214724771856) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002017000365523092) (lf 7969633025762309292040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 8560036937906308562980) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 8264961083723387158552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 747682759690207244) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 8707836055084459556872) (lf 1810635) (lf 1810635)) (node (lf 3211591) (lf 8781713136357328388164) (lf 3211591) (lf 3211591))) (node (node (lf 1286299) (lf 8264925058224903012382) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 11007123492) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 8560027918612425900046) (lf 16443613413) (lf 16443613413)) (lf 3441023))) (node (node (node (lf 4899086345) (lf 105561438314560) (lf 4899086345) (lf 4899086345)) (node (lf 15772016811) (lf 100067638165556) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601103884) (lf 1044942876092203076) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 127554489745446) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 783705505100316688) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 16107044940) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9127198728) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457297) (lf 8707908128071660404772) (lf 3457297) (lf 3457297))) (node (node (lf 118209782161559) (lf 6346391615862070296604) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532881048) (lf 137998239137806) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 9002677717688710758412) (lf 8389402717) (lf 8389402717)) (lf 3293523)) (node (node (lf 8117414155484147122316) (lf 109961766567966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 16846274670) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8560181040999756775438) (lf 16040927463) (lf 16040927463)) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 954848888547205148) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 8264961094718503436332) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 828753601303609382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 891794094777827348) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 8855301946572114755638) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 1130537661385048152) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 127556503011396) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161207443) (lf 9664299024) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 16845438984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 7231871349203642138632) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375405) (lf 1044936275599491120) (lf 3375405) (lf 3375405))) (node (node (lf 48929945329673) (lf 7822284264148849655836) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 1130504671472320532) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 1044912086343614476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 86869740642334) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 101165472088112) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1080994218402152620) (lf 130851950936086) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049477) (lf 7822104113566684741648) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 109964048269376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 630578717843881992) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 117108525703317) (lf 711652312329994264) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 1062934733338279944) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493337) (lf 8560117987306438590472) (lf 123709622493337) (lf 123709622493337)) (node (lf 3440955) (lf 1071986461069115440) (lf 3440955) (lf 3440955))) (node (node (lf 119307280490633) (lf 123155772080156) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 1130504671606538262) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 101164599672846) (lf 1876069) (lf 1876069)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (node (lf 7046897701) (lf 8855337970971087274030) (lf 7046897701) (lf 7046897701)) (node (lf 14564270217) (lf 882806692436803640) (lf 14564270217) (lf 14564270217)) (node (lf 1974385) (lf 9076897045045469675542) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 6420241635954756255760) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 7896161336625625464904) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 81372987424776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 891802890870849572) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543157) (lf 1130511268005314572) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 9076842994153359736840) (lf 1827019) (lf 1827019)) (node (lf 3408201) (lf 9076770970644182138950) (lf 3408201) (lf 3408201))) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 2056240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 8781397854696597929998) (lf 16443547813) (lf 16443547813)) (lf 702640711203520528))) (node (node (node (lf 110510650499207) (lf 954873077803057219) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416805) (lf 7896107282434980642868) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504262753647902734) (lf 1130537660042870852) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1990771) (lf 13153894448) (lf 1990771) (lf 1990771))) (node (node (lf 10035244958226898321416) (lf 95667175669776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 131955623329876) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 118756383326216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424537) (lf 882796790993518630) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532423) (lf 86871887822876) (lf 118208171532423) (lf 118208171532423)) (node (lf 352283) (lf 1130512367651176462) (lf 352283) (lf 352283)) (node (lf 6241820701) (lf 101164465455116) (lf 6241820701) (lf 6241820701)) (lf 3359063)) (node (node (lf 1288063580369010702) (lf 8265105202209998159902) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681115943860034904130) (lf 747687708499165220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 8781713106670514438158) (lf 16577847527) (lf 16577847527)) (lf 702645109250031640)))) (node (node (node (node (lf 1597587) (lf 107212853706780) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 7896107278036934131756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 891803996086911014) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 7969822183543728963604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1008906378532192310) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1071984265065775208) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 135253084520516) (lf 7986896983) (lf 7986896983))) (node (node (lf 46731190542357) (lf 123154966773776) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 85221278351368) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 8707610875103090622472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522861) (lf 972885277557686320) (lf 3522861) (lf 3522861))) (node (node (lf 10330573011789929414664) (lf 8855337961075482624028) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 1130522263658627092) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 7305793435686459179020) (lf 1876163) (lf 1876163)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 900827139401121836) (lf 11074183301) (lf 11074183301)) (node (lf 2617548809) (lf 7896017207143898185774) (lf 2617548809) (lf 2617548809)) (node (lf 14564270279) (lf 108862053597232) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 738672805482364950) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 6420169578360718196752) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 105561438388288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 8559919828922833928200) (lf 134704738771141) (lf 134704738771141)) (node (lf 210014640652350) (lf 130857722298476) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626117) (lf 774702707113295896) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1130537656016338952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 8560172030501967134728) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 7084324430306089467934) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309023) (lf 1130522263792844822) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 127552879132686) (lf 7315693637) (lf 7315693637)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 900827140743299136) (lf 13355835527) (lf 13355835527)) (node (lf 7046832137) (lf 7896161322331974303790) (lf 7046832137) (lf 7046832137)) (node (lf 630859) (lf 1130531062167699512) (lf 630859) (lf 630859)) (node (lf 7584211049) (lf 108862657576996) (lf 7584211049) (lf 7584211049))) (node (node (lf 96217938911367) (lf 7822194185559232315408) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446929) (lf 1080973870054113352) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419557713788998) (lf 9002677715489687502856) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3514795) (lf 1098968476816900132) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301523) (lf 7896161310237346398232) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 1062934733606715404) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 6051171644292049518604) (lf 2056403) (lf 2056403)) (node (lf 3440973) (lf 8707908156658962727000) (lf 3440973) (lf 3440973))) (node (node (lf 10478164998020038606860) (lf 8855256897381701435422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953567416) (lf 16845930564) (lf 12953567416) (lf 12953567416)) (node (lf 7449944167) (lf 972855590743572494) (lf 7449944167) (lf 7449944167)) (lf 783705504496336912))) (node (node (node (lf 110511187435657) (lf 109964250021960) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651620) (lf 12080218164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079625) (lf 1044943975603830854) (lf 16175079625) (lf 16175079625)) (node (lf 16577880275) (lf 15838576688) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225005488064790536) (lf 98965710602256) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93091568025198314593337364) (lf 14362312790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 134149546344456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473693) (lf 1107976775717486630) (lf 3473693) (lf 3473693))) (node (node (lf 7896026205551489900690) (lf 94568469331996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 1062927584632987662) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 129751768203276) (lf 15101305045) (lf 15101305045)) (lf 3178841)) (node (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 1130504672546062372) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 6789077440436839301140) (lf 16577781927) (lf 16577781927)) (lf 83567984533528))))))
set_option maxRecDepth 524288 in
private def p25354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c19a85ff046541961059064a08317f4820505187c616f4828508787ca421a08bc0c30ace045c250503580ca3f1a262c4c520690fee1f183faa10b082c842508789ae10327e0c20b066a3f02842c3331f81420e02f841ca0cb17fc83250818c32159a83fc6170c6941ae0da907489f713ec835507d8e2a165c39d879e897312e42b3507b87da018c27e841a88330fb402c84188a3314644b1468f8b8212bc347462f84f216fc232862ea0f3005c0755077836e41d60198086a0b3172c26090588e671f3439983788a4b065c25685248f7b19ec355477f836e00cc041474d8e9a1ef43bf8524a0e70fb42f9844708311e161058fc089a306a404344cd899a153426846f5875e0a420aec10d0956057429286f50e761e12202c3eb080941c62c181e8a0df17c430547bf871a0ad23c0c60b0b6a09bc32482ba8e870fac01e84028a4f1d0c25587bf0f02149a317c6150c5d41b62d385a900410cb61968398a0d713d42b350698096415a3cdc7bf0f36165a3a4c20b046d1b5e36b8748a0cf005c0605065866a08da831c3e3004e0fea327c66d0bde193a830c66d1fa541661f59058a0bf1bec383505d83c60532283c0270a0d41660209058a0b717d47fb5059889e101282bc3e50bd6135420650558b561952276c4ed09d2159a283c3e30b8212a41fd45058a0a15542834fcb80ca3f2a829c4970a05414625583fa88a3175425f84508ca70fac329504f8bd61374206504d8362015404343458bfa016420d434386860e141a2504b8b92183a824c009000a05ea823c00502f910561f68414a08b116c044431b80be106218bc31b06fa0c5a7e0c0651f81410e0b485890a0541062778414a07f112c2e58608a07b00c4040800f0179060e0c18e05032e3a2a0c1c195033638220bfc183002205fa81dd03b207a398c12a8e8ca07b09641308e5ca07733e4678825719d540e6104803b04391a6e4a5835d14e91a5608781448c7b1a6c2ce86948c7318f42cd8638a06f115c2c9471b8f5e1c6a38fc73f0e3d40d625d8566a067024405c50318cf61a4a817c67b0baa1a4a100c38106f6161c100502d821e05f2815c75d0f861da2814c0a5134d409e087814a8d67024405e46af8d5e16943595023825e408a812c3cb1f911f3e3e787318f761cc2811c5831ed1408635686ab0676140280fc3370a0107b60e781eca03b024405d501b83aa073c05d47b18f7e1ec280cc09101c50c0e1818144a02f08341348020a02b0f2c1ec5013802616d2808c3e500a210323d9c7ad0f65403e1728398a01b082c2fd85b4a017045c27484a0a01317ec02b8234a00f004400b80e285e7318c1798ba68ee71eec3b9445187d6114401b8404a00b16d435a867f0acd400e2f7860a87f30f8c1fc50018f7a1d327ffcfff200239bc11d8e62a003094c1238e589fff396c73e82411cd11c9602a80828cfb17bc30440c38d6a19f42b340bf817e001c06146db87a21c922a2c1cd077e054c0fa446f839a0f0c06881f683ff07440ff446b88d6151423743e18db61c220a7c6c1160105260a48009029d0f7e10480350bae0c24111408b87c20dec1ef40898116001404446d380821002368c0030da61b427fec61b08c53fee04a80bc8def1eec37b4ff98b960ffa7fbc20b066608da7fac5c90c153fce17583989fe301040a54fef9ed626ac052897e882f0fb420b4fed87d6082402180209fd717441ff47b584ce0a4236bc6d70f692e065c18b810acd3fa62ec804308053f9e3c78748882f13c421f84169fcb11047f1c5f31fb13f8625589589fbf04441cc409d83aa02723c1c7ad0f053f7604c80e29fb70fb420b4fd987da10627ebc5f91fa3180415b4fcb87da3f42382cfcb0e093f5623a8f838dba1c2a3b5cf830ed53f4e30b864c9fa3180420c4fcf8bfe08da11cc20b04713dbe2c08f6e9f9b0edc0f54fcb8f9a1e427e4c267057507ae2c181ea883b0fb420e4fc787da180420e47b78416180411c474587620f72373c7450f6e1b9a7dfc1cf1f7d3f1638b87678f9a1d9a379c7ad0de53ee633d86908a473ee42914fc38f7e1d0a7e0c601046d1dde3e687768ef71bec3c946dd8dba1daa38cc7c30e311b6e36d877a9f7f0ec40f64fbd875e3e5a7ddc5251f731d0c3df87809f6f1cac3dd86fc9f6b05a40e24fb38e861efc3d14fb183a207540714faf8e561eec3e24fad8bee19327d5ceb70cba3ae27d4c267056d184e2cc86ac8c2318442cc86129f4f16942d5864c9f4b16642cd864c9f4717dc3564fa180d633ba7cfc3af07b13e761b28f729f370d1c1c682be9f33083410783989f2f099c14b4f9580a6021400380e29f27016c07146fb8f861bea7c8c3b305211ca63e187289f1f0fbc1f885669f1b0b947c5c26707660e627c4c1cb0afa07727c3c3b5026a3da27c2c1ed03d20ed40a54799827a071a392c1d102ce07fa389c5c90c11194e2ea84048ca31ef438940e98ca2168c32940e781ce003c07446e18dc21c92367c6cf0f32165a7c1c7af0fa13e063e887238f5e1c8a390c7cd0e413dfe08780209efb07441004f7b892e132a3e0c7c30f813de602980e29eef1f343824f758fa61c363cb870c9ee70eb41ec4f7184ce0ecc1494f6f876e07b236fc6df0e013db637d87c30dd93dae7b58a2b0146238a7b5c0a1014e245a0f5c1cf026e07aa7b4c1cf03d53d9e30f83930acd) (q (ReplayFast.packedGroup 6 0x117c32383f508ce329c7a7875b0ec21b4c39c87c71c4e129c35d471f87960f72178c2f115dd11ae2c090a685e32c1451d8a8d075218b42bc845f0c72120417887c908d61aec3e3876108da029c4dc446b88be1a1c4dc83a90c5a15e4053846d0eca1c0c0f0811d15ee25ac2bf85370b261554235437985c61cca178c3a90c5a15e42c083b103da027c081846d0eca1d8439d871f0f8e1aec1ee83b9079603a41bc8375050b0bc4142437994d6098c1bc8283194e0a8c5bf499f8b0a4522235c4c709960fcc08d914b08d51f262b983a1137618b434586bb0f8e1f243b086df08ce454c1fa899e937715cc56f89bb07ea029c8a9914508d1454e1d08573014e048c0f0515181b61eb28a7c537229b15fc2c9514ba28a07828a4c5290b25451e2fa82328dc31b843b651458ec21bfa8a1c5fd083145062eb821ea27f118c2b3513d8f8e44ee3b0846ca27344dc7b983c907ba0ec44dc863915de2c145468a3b014e18b41098e65207235fa89bc3c9226b0ebc1ee5133816a07b2898c29104d618d2897c4cb098e01043e1512d8b9e1a4c2d586349ee70f241af8f72a25718b45825129807e0872893c5cd043d3efe2c08fbea24b16040f6512380c63f6a85fc3c9217d03ee07d91218dde1c2a88fc5cd223b00d4110478f888e1e3a0f2c039029a073c0f285669eff016c7bf423980ba08e283cc05b20f2061288dc05f1f194466338860ca15712bc85551178dba1dba88ac5d908921d0a25ec05d09790096012842f21a5444e01d8220a2071764881503f8ce240fa87dc03f21f544462c48f7ca21f0014111505d80724172886c23505621d227fbc0611fed0c3e01f85d7061e088a885c77909bd442601e8400a20f17640218406a20b043c183814aa207010c20244eb89d613942b344c189821b4a880c5cb08961d0a87fc46d21fb1d843b7443b8b9610ea87dc5cd21f30c1c11150f780c63f8a876c5f321d943d61728340a1e717d4878c5cd0c1d43be22a8610a1db110418d44458be6111430750eb80c2433a21dc43b080543a63008234a1cf107c307428b860a0a2a392c1b10e4915263b98548a1cb175c11150e385ca0f3c1a050e18a96140a86fc5991fb143761d98f96a1b7058c08c50d980aa06bc04350d7806a015c86750d58b9a0882869c4ab07f50a2e145821ca1a300d414a50cf8bea1734866c749046a088c1588220a197176411150c9875e0f64863c387052d431601b844d0109430e2ec82208da3421c26b874c821b043404680290da1430602a81af01011b461f286d1210d41ce01a821c8de701648394239856617ec11c44bd85661bca25cc4bd0971421e0279086a17f0d8c1ec50bd84de16d285dc7a30c0d42e62d186349f673ecc30350b7879a0f7285ac4a30a7d1b9e2df808d005609e405486e707f142ce7d29002a0c317bc83050b18b8e182a857c3370d5d0c2e18584c68a4f149c39f50ad8afe1322855c5c107f542a62f8860ea14f0ec47b450a5879a07ea851c095017542861738118a13f015c0424ed58be21ef23cec79d1dc23b241238ed4a0a3161c0fe504f80b23f6a3c7c0590f1d408601b8f9b8b96100a7c2c3cf1f353d9e04a83ee8f9b171c30447c38ba2100a3ddc0ab004119f67d2867c8f733e9c84647af87a21eb62c38f7c8f3f16040f4479d8f3a3b6c1218ece8f3b092c12e8ec68de717ec11a40038de6000a3cbc60108351e3e2f9841a822f3e3c08b415d831a05723c6c5ff20411e2e0e78f848ec71adc7b3462f8cba18ba181c3e5209d0856088830283bb072c0ee41f7839a07da102c2050429077e0e581de83c3072c0f041d9839607620edc1cb03b50fde1f183f687fb0f8c1fe41f9839a07e20fac1cd03e907ce0e681f28453081c114440d87ca103239fc42d20a11c3e39f870e8e071cfc38146f18e7e1bc239dc7970ec51b6639d86d88e4f1cec39346e58e761b9224ac78f09291d4e3c787528dd31e3c37447618f5e1d823acc7af0eb11bbe3d786ee8e571eec39547378f861cda36ac7c30da91d763e1875c8e731f3439c472f8f9a1cba3c4c7ad0f71165e3cf85968f0f1e742cb45498f1615223b7c78d0a911ce63c385488e6f1e242a444958ede12521bcc73906f11cd639b83788dab1cd41bc40038daa000a36cc6d9000541c60e79070a0d317e420a5045837641121a2c3ed0689402e214906886370fb418d4ffd87e2402a1f7c3ef1ff91b4e1f586d2a13b0f2c7cf441780c6105a7f5c3eb1fd53fe61f58ff89edf073c7b7411983a60462342c6b50d0908d610582348467082c119446387de118a0f3c1cf03cd07a60e781e883df073c0f742238412088a10fc209043d088610482208463082c118440187d61002203c3eb080d187e35b861e88370fb420d42ed841e0bb2250c3f109410876104821c83fb07440fe420383a2080a0fdc1d103f5100e1f5840287ff0fac1ff4fcf80c23f3a83dc5fd20f5416e030905a8f6f01943db4fe987d63fa284dc49709fd42660af80208537160c0a54295852a0dfc14d50978bfa3f62828c02f20a1425600b80b8a01301647c6c5f91fb11c062e8874285630f3c7c642ad8e020de43cb8738846f015c10590090bf60ab41588236a127015c83247158e761c52848c54d09fd08de11b908f86560e62846c5f70d55422e040800701c93f3e105833b1f9d1b46368874ea113) (ReplayFast.packedGroup 6 0x21362da8685a31a1a12252c55b081215842848c01175a304423284dd14490e7e005800d071e15840218c07073e2ff2170c393071220ec15b85530ab615942b087631042002c006838f16320b841f9884d04a6093c5998b23073f17d42e590650b6a1a14225904a85c32c64583827907020e4c14b8821071220ec15d8bed0cba008c0e481cf03aa074459385bf0c5e11943d487ab12f627043748fe70e4e0ff4071808f8aee031414e80ed01520b8404783bb073e07dc38386fb0e6e12940ee4b1987260e2441d82bb020a07540e88393071220ec07182ba941b12bc17c8a0c909b213402180371631213659380351801210e1999048907720ec5e7884310762fdc1288253046a17d45994843969220841c08393052e20ec5f68b45006e210c4268c00908700dc129823b108611946378b1f183520ee41d8bec963f17d411a483b83aa074c7f68821006a0e041c9829710762c1c1228b4f046a17d412f8b5a907709e441d884d88ca210e3238a0490772c9c1228c1b046a17d4411c25f18dd20861c08393052e20f4410838107260a5c0e9838903aa210c5a28823056e082c426802090472d140e981d51076208c65482a11856082c01085a70469208e41d81d503a203ac0e981d5163e082c01083eb10452d165a2918f16bd2d1613a827918152c7e58f82a3053e30b258fc5650ab6154c2b08b6905422e02422c1d503a203aa421c38107260a5c625884316a120861c08393052e20846258b51108a210e5fc827b03a60754421846518760fac010820b0b42304c201844d108f08fc58f484587020e4c14b883d83a607544224821908e0e041c9829703a60754410827704f221145a64821908e0e041c98297107a074c0ea8c9b10422cdc5fb8845844208242cf80209087074c0ea8843108a0082410c39303a60e240ea81d1056a20ec411802110422d14421482383a221144118b4581a22dcc2328b4499370e041c98297107a074c0ea8fed1936415c2298bf797ee08ec1288b1a97ef2fdc1228b18a0af415c129824717ed415e603823b184d326e0ea81d307d600842d08402966f04147d8484787020e4c14b883d03a607546158b37004208244234b3787020e4c14b883d1856415c423c23b181520f60e981d5041600842cf883d108e088460548478b3e17ec1298c9b0ce209443068459166d20f641e8277108a4644423825316b5211e13b8846a32309dc1f5846504a631bc423c6710cd2211a41ec59f07d620f413c884508ca0884600483d84422d3241dc1d303aa20f441d8020a31f09dc5a650578b3e08823a6c4d50e9a415a8c6c309043d462e05381dea2fb15b405381df228a45f28c4c5d10b9e131a8c3c6b70c36159a8c2c583013202442b3838303d9460e2b88ca6a30305cc0bb8020a2ff125c29584c8a2fb15b4253517b85a601ac07f517987a216240bc81fe8d2f16942cc8696a2ef15c489e517587a2059c0fd51738b1205a40fe51558b1205a40ff428787a205d40fd4281850e0dcc140513d874e02840ef46198c32118a25ac4910a2212d2768c579227a455215ecd0f1dde093476842b9857a0e1c15c5071826e41c28afc3b522bd45c62488738a2df12a456c4f878b023e1a154c647055145b61e582b6a2d717fc1195169824e127c08c5167876242fa38bc3c70d4a1c5a8b2c05d0461458e0538282a2c31cac17e515f826a079a370c2a90dc211e28a9c3a722a61a2c38187cb22a93dd6115836a8e2f056c35f8f7503f109fe399871704fd45762e9821ea2b7089c1535159875a42fa4cfc57f133d455e13182c50505455631685790d7518c631986310b6945461db80b503ce049c0998075202e389a8a5c0b3015a00828a4c2e5062944e622f8466a25716047b78f69007202bc0938020a0f31cc43844faf8baa100a7a8c5fb04653d3e2c08f689c530edc7144ebf8936046272ac23f1df538a62c091329c4f02d40f38297052204cc52d4b7f81a207e256ec29715430a4452dc5d3044527e61d7871e93e3125c2804327844e0c9a4d4c0b503cd0bc624282f08dbf15f436f47d18b0a14c42c947c588be11e23b6cf8308f11b6e2c386da8e5b0f4c8a844db81a2191c23c87690eda1b7439b870f0fa207e426d86be85e32c1417883af090226a42bf85810e3e03a455089f08dbf0b8c1d2868b02460bfc396872b0dbe1f140f086bb013e188414b49f18c7a2a344dc8add15de2bdc535868b02460fd43238e290da63d424d4caa105e20ebc899913909021c7c85b89a893db056c2058fd503f126a61d783dd077226a471389f116fe277c4f689d113f2102c22f86470d4a296c2394e278b0a164c298896a96ff03a43578ab31bf22dfc0ad8afc9bf31a9457e4b7f94d6191c0688e5520f237e24d4c9a916fd329e08e81dc96ff2a344dc8ab313fe0e9408e854520be0772573c6350b4618224d4c5790afa26a2569cfaf05fd2a8617883af0e3e42dc045836501d2120456e8a6b13fe25ac32380d100e2370c0828cfc8f8f0e1c14944a788be11b2178c2f1075a44e4240871f094e15fc4cf90b701d21f1c4f84a5b8ed61afa4f8caa115a6296c57389f1077e191c20586a501a21afc3b5847a9377050c7b447c785e20eb431c871f0f8e3afc3e4c64714d5129e24082f1075a1c7c57784a70f8f44ac51d44a795ba03a431c8a3b160a29ac57b83a90af2))) (q (ReplayFast.packedGroup 6 0x6ec0da81d303aa107c03e85e700421d241f6831d17522f845c4804f17ba2f9426b815c888f171c2fa8780856701dc0d781bb0ab615843e682b30b8e111c411878e85672d843e683ed109a0aca3e6cb61166e2d8403b8b330f9a01fc03e901b011d1f362e381af0ab615840dd850107260e241c790a9068e257c03d85e70f9a19b415a8b5092bf257c0424b6180ee06bc0dd807900a6015c02c8b330ab61584280839307120e3c2e3906121520afc1a38b5196362f445a88b751916321463d82a5064613645224b5197da11c45bc8b8509ae0c8c3238a4496372d8c5a88bba80ef01dc58d805300ae016402a8baf17662d8c5dd8247178241845a8c47117892c6e03b81d303a2023c01880870bce20f45a88ba902fa05ec19b8b1a96a30acc7fb8bad1766094c5e0483d851e20f258dc55b0ac2111c22d84fe80ef01dc002895f8062023a393c1d303aa2c6a159d057188e1c9c609410d88a6408203bc10d020e023c03b805705662cca185c95f17b9043658c81510ab6154c2b080890102107c22b84590886011c02980570a020c2c2648b5f16c2174c110828f021a31bc5d08c7f12be323a086c2070bca091c5b68b51188630fc0868b9296c315842a984c90ab605442808b6116e22dcc4af8c050482323a5b9cc7f0482300a5b8cc01048231ba5b0cba104822e325afc5610aa613242ad81510a02308c60f8c1b1722257e26b84ab031a257a46cc8d9014e23ea5adc3930702073c0ea80bb017e00ec1494b55820e00c40424b53839e02fa222c5cd088921360e981d510992d3e18384ca969b00140754b4782b61a945e54b45989e09146164b4180ca43a259dcf6b11912cce5ea8be7048e2f42595cb2b1826097c6134b2b848a09346234b2788ca2812092c25b182d000e00181248f0319cc3054637811e2f545a480f101ea2d940298b14811f023c3c08b190c6d2c8e5938b23084610b463d4b2798ce31bc2138c6a96472c8c63f4b1b8b3e16840104b198ba200dc22684028c6f2c645ea86370412082c82b46378f0218dc01a8b1b17aa094c5e7463796361e045ea81d303aa008412e8253048e18dc040859f164d18de58d8bd503aa074c010825d0b3e1e04047839307022cac22b86370522088c5ee8bd90aa615841ef8307098e2ccc5f284ab11212cce5ce8ba5165f12a44484b2b848e094c12e8087164f179c5e78bd117b2088c1b087488c6f16b42cf84830c6d2c8e2108c8e96372f9c58cc781011e19cc587c4590c212c1e2e3860e8c9f2f3c1278bd88c2f185c3274a5f83a607541f58037004121361048035004120f601a883c904742a428147818f022f9c4118bd5011e0e4c1c085c70ce621341488b070c162cec0ea81d31fda0e4c1c485f50be617c42f38b1b056e00fc15090ef161e2d045958b270ab6154c2b08b2f09fe132425584d514bd2c1e5ea8b0710462c642fa85f316452c665ea8b070726208c1c482bb011e19cc2e38b19046a2c8e1228c2d183e11c45b44b1988821832583c08f0ce6171c41181d507260e240e880eb1453211415b4a0d89561d324bdcbdd084a2f82426c08f0ce6171c31b85a30c1521162fa860a90471e044118be690834004269840c907719bc7e94823a0c2023a410c0a711ad1eae1c9838903aa07440758fd106351e065ea825f16291036025840c8ec7185c806472784822fe2185c1d3039e154c2b0814706160512389c1d303a213c40be46e7842e0a4232ec5d10893112420146098ce618222f3c1d303aa41b2252c67321dd0ace339861083931b14548408f97aa023c5f540a9811a03c4054408f87020e4c14b8821011e072458a82b3006e2f7413c84a485672c1c01b803500662d145a6825316b60acc2f784590ce21c4a159cb47169a2d541c08553071e15845b08319099e28320e4cb49011e20841c08393052e07242f3865d04be2dec42282b3048a309a32ec25f0cba31bc021868584a2301a32ec0f5084a0e7a2f3c5e704be31fa2f3c0f504f217e47ec841f0872179c32e8fb10906208c2328a290cce2f9a32ec27916e62dec232866711ba120c51445e781ea0e7c41141c984a20722252c46514550b862f7903e839307240348bf704f220841c08393052e074c2a9856103aa3fb401f85cd04b60b848c684cf048a306c5c88c3108ca12bc51142e1848a305a0e4c25b011e17bc07a82791042002c006838107260a5c1c484bd046a0b842e681c90b561e021cfc4650dcd0b861c08393052e156c2b08bfd20b641945d68c110ce243bc602850309b228ca0e4c4bd0bde00340e981d51fda173480681c916e2315c23290e70dcd07261c7856120ca1a12047c821001600341c08393052e15942ad83890aa60e3c2b0876310760adc170825104be096c1cf808f181a327c0e48c60873f0e3c2b08b4d16b62d4c0e4c5cd0bea4194426408f8aa61594410855b0ac21d8c1c9838910760adc170825104be096c1cf82bb0046002c0068381052e03d42528be7011e11948768c66811f09e42ad856111ba023c6008c5718ce173484290651f8e1114281408f84f207444e081cf12f619740e485bf0c5e1ea43d586e91fce1c9c04783fc894b129463785bf0c5e119421283f98f523f9c1fc44a58bce0f9413c86150bea12945fe8c570b9a16fc31784650b6a1e9c42086770d9d12962fa838f0ac2416c83284a50b9a) (q (ReplayFast.packedGroup 6 0xecc10b8f8a98570f341ed41778b1205dc1014bed8be23f4c3564bcb8146076a09acc7b1ba204d41e58acc9783155c057809c97770eac3f446e784b6097c1228f00834b0694384422587563e2209acc7b159a37441e483cd14ce0b245e08dd1079204d41b28a67179604d41b28dd1079a0f241c380ed00d21b9c5dd8aae826b37441e48135079a2e8411241359ba20f341e483b916060ecc5f68a4713ba0b240658bc50e0e1c2c37d86ef185642f409a81e71cea39a404f824901ed42f61dc894f00d600a2615c993075630aa373c3b320821b9a6d7c0cd05ba056c6d746e78dce0202837c2e506790aae1e28aaf05562bea0d2c6f70349374663d906f15992eee5338bbb0592089c85580531ba142ae16482271a2542663e586baa1170a241cc506f87660f725e5cbcb05923e844a7506d81760a42833c1ff00b63df2832c3b3027e02dc0f3505d8102410401981e6a0af39a46da82a51d0141060188080964b30c4592825d166930c65908c3904c23122112c225046645942fa8a6705922eec6638c3104c2378281fc05502f5332601880829987330c664825719a140862ff805d0469406e2f886aca027412402a8080a01b208c7b680f69fdb3fb412a82491cb13fb6676823d19d53f867f0824b049233e27f0ce6f04c233b27e9c59d0c153e060fd805321150aae352864705563e0435f4fd198f62b327e3c05503013e2e01882909ed700240c04dd985760ad42fd8dd580ae1d226e5cd951a5203bc6ef4ca9801e02ea653d0492181327e1e98f8a96db18cc5b64c9b811233ba647c0b705210aae32382aa95632b6c28e8af483df160c0f747b7a2d61edc11880610a090aae06782aa94d329a45584c8b973a033407d4c85a0be1fa263fc0a11ae92f068b28bc098f71b145814a69844e29a2637c54d0a0131ae029805b037d319e0d981fe87770eec5ce4c619f96141262bc16d08221412605c20f1815313e0b290989897014c0424c47859a30ea621c40b08e930fe02a80849877039c6da4c3783a60b9c7c54c1781be305a618cdd922ca3bd2616c71b0dfd30ae4c987e9153d309e10b901c98473df40488bac983f2bec2888af4983704b409f8020970315e43168b8092cb0e341bf8393180524ce4b2815b1265305e06e8020982704a40104aab929e2aac0aa89dc85670acc5a24c1186260c5401f8220981b15e42be89a698170b9c0104c07856e2f9c15d4c059ed22f840f64c039f3242f41cc4c0187762ff6066802897f303344ee4bf7807643525f6cbcb14cd2f9e02e874897c300e405e4bd983da3da401c86b2979f293c1648db5149e2a548b28bcb844e0b247344bc5819607da358c59d0b321ac25b9cb7306312e461d98b90978336d45ddc0cf019a273a5d9c21905292ebe0358968975b07fc7be805b01c92e9600b81809743015c1184b9d819a07da5c9c21705292e461498b8d86020e620f7c14303dd2e16183829497030294253473b8c5a1cea5bdc3d107312de6135861e93770ed44dd4b7582b607d25b9c38d05311cee05282828e3b1cec38e4b71876a3da25b6c3b30432099c1494b69814a45ea324c6490c9616d24f6c3bf13d92d8e4239150888f10bc2234b61839e46125afc3a722f9149e2168526873f03c41cf4b518746329a5a3c02f21a512561f4849494bf0e9c52f48238756208a3e6c0590f991c4e03187128a0f10bc2834b45805e42aa59bc3b7226526ee2c189ba96671734111428b80760a2a181c3ed2081013e027830296570f343d641eb876207aa591c04321852c6e1e6915494bf15ec8c54a0d8b0e14dc2c9495f9fd21c0414848b58aea047c1d581dc8fd315ec3f444f58bfa13d420d484d876e44aa423c0b522bd02361c3837b052500a60fb912101f9000e0468029000520f60aa81f49077059c1e8833c904715f40ef47e98146077a3f0cfd503e51f6e01c81e320ce41723e6c44316a90a362e9828d04411e5e02a810f0352060236bc6d70f2e097c1268dd08f2f37841228dd48daf3314663824719a11a3e662823b19851a166e58dd1047e331a327c15502ae27820aec1d303aa05722f3cb4901de2d922adc1d10fb61fa45a387e08aa700548094447832e3f821c7c38f116a047c460438f82460484457415d841200ec010412597d601de092807716560e3c0ae808f00ca049403b838f02ba023c595805d0aa6097c5bd8c7f08e2111c64f4553824a01dc595838f02ba023c02e8c3f16da11c462784478bf620ea1c7c38f188e09645fc438f84be1a1203bc07716290c2e20f8fe8824b04942e3867320dd04960928077088e057458a808f00c2018c02d9061168a0c2c2388c3f048a307a185cb6d048a2da2092c077088e057458a808f024a2ecc1228baf20c2019402e8b1a824b1294327838f071217d41a3855b088e171c0ae808f000a088c03b8b15024a0c2487d85610be614242a984cb0bce0d948838b5f048a30fc5c9830b1885179e0df836c824b179c0928c128bcf09141248c3682bb00ec0ae444780ee111c2f3464f8b8e1e022f3cbf71826211c5fc42b38dae1a3a147c1a9010105762e9828f044101de0ae8bd100ae01dc5ea808f107a193a0aec07717b2090c5ea40778ab6158403b8187036a06ec0d78b610566082c8328a5f0a06111c0ae879716462ea45f08be517122f745f9804f141905761058a5f035e) (ReplayFast.packedGroup 6 0x3b3e07980f119693b265ad808e9a1b0164683c03501091c1638281f492e702940508972971b00d46254305860a2e32681cd0d04c2341c12082591a05098668682610496340a683cd07049a3b22686cd0d1d9e08f412a8d029d9f3c0411f8d369a1b3b8476782491a1947ee8fd91fd0482096468d51fd9a16093476651fb9dd2353411f8f0696e70ecc01e804116e547e628d851f15b147c62e690a8a0df016c02e906e9ce315bc2b68af091af235c8f842a385460a7c73851f1a3e2280c16988ea9e130a8c14f8f0891af0b6c46b4f31854a3cc28fbc5a50b321a428fac2db0592271a4dfcd9504f63b62467c9bf05a6233a193c3bd064d2b962b7856d0ad62b928f9c5150a362bca46bc2c705a2235a5d2c00f17493b4631683a91da147c616482c111b547be2c18b36a3db0044002814ca3bf0a5c01f8a5a85f70b8c08e82fb23da08fc8ef519d82461cac8d142fb85c60e8c08e8545233a0bea8f6c3c702a647b28bec15522fa20f28f6d18b0a892aae81c912903cd0cae1cc832b056924ce4998aaaa38f175c3494df78b0607b22a9d1c70aa616d24fbc05b02f924ce4fb89329beb37d43328df6867302dc09981e6822b0ce408a42ab80a60aac07151eb9aea33bc0778db4985b001c6164de3800e00140714dcf806a02026e6c017002203822a9c55300360382661ccc304c2373a340cdcd1bc609646614115822a1a041765079877e41e28eac0cf23a905d61e086a502ea1f3c19351e984622e8403081bc92eb072c0e68974a3cf0f241ee51e586c6022a8f1c3c102e900a60658028978b0f145e249af823a26ba7c1cf830f894786008814aa3bf0f040a9819d833a07d28eec2131cb5476e6bb90391cb9474e01e86b295a72b4c8e951d99a5234ac2138d26a3af29a466450058bfa40128ddc59923750e8613183a10da91dfe22b877ea3ab191c3e251d3874a1aea17fc34f05fd474600380170295473e7d2907ea39b0ec485b4c85990a2e728e5c65f1cf947262e98634a38f006400980e086530d3c1944379877a0de27dbcfb716a147161d1811d0e562d42341c683093e0bb217ec2e305f9470e2218082a383005c00480baa37f005c05d414f829e2c0a8dec34f05f526be09089aea377166c32a4031806202ea8b0c3cd22691cd68b08734a3730dfc56651b7817e35d28bac67b0d5944ae2bd84a683b33edc0ec50338be616d2810c3d1225506860d086fc907700e48194167a2ea059c810883aa36b0a442e991aaa36708ac15a51b184ce3e5c8d7c293235b00ec59951ab806a088a8d4c5c90c16169434951a78b9a0a526e7c2551b9d46962fa8be6a3470e8c2bb812303b94686019814496eb0efc5ba519f8b321a4a865c04321951cae37e872b05f541e60ad832920f207d28cec72b0e11466e2e48692a33300240088080a13315f41d590991045465e01d90e4a31f00ec01c83109ed713b473d4ca7955e1a9457d4c7fa0be297a5fcca691ed602f25e7c5fb0c992ebe0028146959b0aec15b805d203129a600780050179253e1e381f485530f1c0fb413596062b348cb82a9129e03b41d6836518fe04d45348baf19dd29a61e98bf8826b31fc8cb8365026a03b44b4806b19de2f3c5344c7f826a463a5fcd05d01be01540fd4ab1a2f600d4188494f9fa23dcc4a78fd093272ac44b4494fa32e0d941d6813501da28dc8c78ca7129e33bc4c9905d00a62fe46da4993929e33bc0768993179e31fa653c13506ca463c4fe896901da054c0358e2b194e33ba8cbcfd1055246561d69014a3272cfc35c8b388c77173c31d4f79856e0ae41368f7893ef055c0a989f6a3231bdc384518f85a628da8c6c0610571462e83c8324a2f70c448bd8220a17b014c80c41758d4a1afa0b8c17502e20082814cfd300c20ad2806c3bf17393f4e15d82b51f0317ec3a442a9a17a0aa41af8fd098f733e4676824119d530b600280e494d33e046ba42ab800e0202154c2a9075a3f42154cfd1055630b41e68135217a3f4c1b28a67146e098c534854b1efa031463d82a89f0340a451b42a994ce2ebc07b86eb0e420aa2534ca3703da40a45d780ed196a2e847c08d73218201545348009030216247be80c5201a26da616c135185a28dc63dc0a515d50aae1558fd0979f4104018800f0171253e035894e8557027c5e783cd026a3f4c0768a6718461624557822705552f3e6168c7b179d30b609a90bd1fa60d945338969185a27f2814c0a120512b363628acca30b127c2b3419f8236067a8bec70903431bdc0d05113a2f6444c188517b8622175c18a515f8c7239fa85ecc7b01162b32370c3c5019e191c22f86e096f70b945bd4281814a18b4140419d8e121bdc0ce47d38fa61afa616c0cb078a42f4375806b01ed0a0e6168282a2a3016c0bd513380a60202154c3c5019e0aa2895c58902f2080a874c5fd0d5909f6616827ca1cf0f347ce4efb84ae3bea84cc7032131408681083409a07345468182571a39434e2af85510991430e37c83c5217b3ddc5e2508b8dfe0284131871b04f93f867f08cf11cd609347464fd385920b4c50340ff9eda03fa72ac5771fa532a6820803119512f3e52780cf179d34166828edb1caa34aa682cd05049a09647634fd3823e077261dc0cb18753e2e16d82c9149d3e261d983012115341668282411a2512d608f84b4991f0ecc10b8c8e9ba3)))) (q (q (ReplayFast.packedGroup 6 0x108c2108c49192206ec085404d808e107c1ca8383009a02240838be30232108c5ef8b2316320a5a021c04316450466023800300a6015c02a804d083e02240838be3072a00541c181191786447c14b8b19177210842528bbe82332f4c5f1838b072a0ad435b86b50ab20e442af820902322df45b785cd0b6a17c42f783470a122e1c9128b8282332f8c35b86b504122fa42e685b50bde0462026c38b0006014c2ac80550406015c00a80470d6e0e5435a8391041201d40268b7718422ef41858c810b9a16d415a8c410be20a7c1a38c8d064623a406689c48617000c02380571842092c62d81bb061501360018057009a109c21185970692092c1c18391184a30740db84508b2f0e0c1c8830b037606dc62c845188a20c52185c047083e15442af8c7d244e440c1ef8b4e809b000c029804d17d217bc10ccb67023311c45f7410b9852090c62f404d87160e54001805300ae0ad403a80150d6e1ad410485b50b9a08646248f9d11ad000e01a8047083e0e541c1800307d6167c2d3822104462d5414b804d18fa18246488c81084231c2026c41f010e169c1c183910bca412c5f4922107d62f7a001c41f006a02141ca856300062d549164003806a107c0438187010a011c1ca838307160e442af82090042042c1858b55020a0e5c1778c13023206bc0b08ab11fa60a5c8f48b190006311462e82431849000e2cb8c2116b22ddc6348b9b040e01341f184ab0005165e2108c1d187a090c62c4397872a0e0c10e82230ba60a5a185d04d20ee0462023c04706162f7a023c3ed0d6e0e542b186b5072e15641c58551072208241f192350b7a10c42cb8623200a16d42ee85f90e2a011c031805f00b2104c5898347057e2c3458e8b43167a0c8c1528207148a08a4322869f20f91c5691a84310412165c311841f085a1c5458e824716411c5610483ed0c460e542b183910abe00d468682210e2a413483b81190042452c916c10501391c5662282471849179683b81bb0629165e91a842d0862107c277c5d70ba616642de83e30636437c023806300ca01645898b1d16622ce459f8b0d0bca48b459e8615054a165c2778b428b2f081c33c83230b2e1c54114523787da0e542b1838304121f34043809d052e0084094821ca46b1e6c5f451eb840e0bbc043818707c60e542b183910abe04140838b7d16ba027402680211826042c08c8ba3000641342558c908f3708242e690328c471adc35a83ed23d5000631180010f3548ce35a85ff0d55441601f910489df1ad427750e98d6a43a2918c423168913be2fe84ef0d5544562de843120c5010e021839507064452917c6b50612471a916c6b7072a0e2c2fc911b056a195288ad1150cba0a5a819c6b70d6a0fb48194a578c82295a25fc4bf0d21489619184dd244948ae5a18c8d084a31e2914c5010d5d489e62e842718b548961508a44a44713c4891522188462f8a63ecc7d0846109c6364c7d98fa10b4634521f97c6107c2118fe917bd48760d49026a437166435551978bc6179461045bb8b7a16ec63b4d738ce235cc24291969ae7486c24280bf1ae632d2907c57f241d35ce90e8485017e35d424280bf048e35ca90ec47f090a02fc6ba8d0704a635c26c6c2771b19341e02b8d06a437121405f8d7504be12143389197817e35f272cc59109d5248e2ea8f7a922b3964491862d12293966314862712311f4e1d881e68d4f13542f586a68e1b31ec12c824d1cb1170e1e2846f0c8e1c343e942058b0e0f340ff4027804e16fc1fd402d805a170c10250118612465a268c055006613422f6c05301050fe62f690108057119401583f90c5d486672e8e6b047e33c290bcd250842349a90ac3b11bed484e2c289f0a423096c12a8edc975f00445d7520f898e46262aa85929ef715fc2948f7aa103462431a86b721014836112905f03e948265a8905f1079460e1d790bea21f17cc20a4cc381a21db20eec3a303b91a0666186809e433c84218842b1e393cc611982310b32443a615c21d043e00142cc8748979715ec5e547aba2361eaa606c3b1185515be2b78c0c941b15fc5064f098b922112713c3a3230537ce1c981250c420e0414b44db878e136a6efc3b71c4d146628f85189ba73c246e98df30542377a784cf091e623be2173c017028d03060078005018104a609482e68173003c00280b8a3d718042da4ecfa3d63b3c66080f51ab9372e6e58d67a412333c07a8d66a3fb3f3c27f4f219e4210947934b7396e610027a3cee11a7a3d1c6a64d1ba3fa35341238d1aa41734ac69284231a4d106e2cc841aa41303c40798cbca40b0294768520384124812613c3b30526309c14b4c31849a3052592cb25186107be1da81ee9a17342c901520799de39f41268e6896f707445bd4b25964a096c12f8c5e9837306c7b44f4b852600ec05d4ee19dc23d2c2128f52a40b08341494f478846350a770c42b08623d1a467c8cf05b63b82901cf151a52095476c42e7893e0b9a900c2cd1409304660885a50d2147fe2e485cd062547f6122825f1e0d345668a84009a3b1a945654b7380862dca68ac3b5027e00f40f346e78dce3474123825d1a2934763738d1d048634da685d1fd1a3608ec68551fd84a20914766496f814625ba86dc5d322390b9e17390da935b15bc2b8856d13593b8646582d1119d0386003800501c1304e0198c13010d) (q (ReplayFast.packedGroup 6 0x1c541ed8457009e009c59243db809e0e0c1c583db00060fe657086c5156d0146631825d18a5013e0278027245e01446518caf07f21036619824718a501460278bf5081a009c00183f90b2e30a40288ba303460c1c0dc91290ba611443468b3480a30144638459784522f4c1fcc6b50bfe0cd43564229848e2f5a028cb450e82194480085970bba17fc2fb8c29194201441fc84d304521aba2cbc6b50d561ab4269833507f230a2228c457053e0222206c04f004e102400186b50ab2157c6488c6d1932178c9178c97081a11445cf81a30b321aac80f86ac88a3102435a855f0ab21e346128051168a1d04328900107f2134c3dc86af192a08a618e864704511036648840d112231b400185510abe00d41ef84c7192e11445cf906b060e06d48f044518cae16f43a3440d8cae31b464885bd000615442af848308ba0f7c2638c9707ee1d1c5cf43f7806a0c1c0da830ba332052a027c0270812114432b86090616013c648859708b9013e185860908a2195c2f5802707ca000c91784570b82103459a8b3f0b7a181c3d187a11f864004918804f16222c4c0d181b9220a128c1fb440d88a2182418585c108fe17ac0138003081a068c0dc85b70f661ec43d187a11f864004831804f094644145d547b3834616dc0dc869d0812000c2ac855f0f6614245e1804f0e9e3f0c85a90628f67068c2cc8ff718521a361228c48881b1144304830b0b8248bc23f85eb004e000c2a8855f099e1a346518ba3168a1d04800804f081a2f0c26981b30a7d1a3691785eb0b7a1ec43d18fc30006097c3468b4518a51a3612f8b948b83000c917802718e216ec2f586570c0e1e84800804f177206cc22b8b29081a134c23f85510abe1ecc267853e8617182422886570bd6009c00185510abe271491785c118e216ec30387a12002013c5dc830b1652103434684cf0f67068c2cc8ff7049a3072346c4d3036615022e0d22f0cae009c52281b30b82128c882868d17e11ec632b80030c0d1a362578b8a8b8317042de80270cae29140d9830b245e17ac1f280030aa2157c1fb81a3099e1a3459f8b110e8f3ecc5a2468da0c6243c420874087ef000c2cc85d31fee000459f824d186500062de86790c0e1e8c7e187b1222a0fec1fb868d00022ce22e0c0270cae29140d9830b245e17ac00185510abe328c59a85c10cf22ac43a0874720021ecc20684d315be243c26781a30ba6327435c868c921f256429e806b090a243a56fc4a3095e44145d14ab18b82000c5a290631746128c8824a4597d2000c2f585bd0c0e1e84800804f175527162288657004e3244304859711232cc412f8c448c13009c3048c910e2b317412e8c44809b175c026469f80562d72304c6090c8b009c5f446098c1211442de86570bd6009c00186070f4240040278b2506162eaa304c02718e217ee62c825d1879165e01a8c6d0b7a17ac00185510abe0f7c2638c970c0e1e8c3d08fc3200248c40278b9f177e0c1c90e44518d7a009c2288c91194231240138219193a1adc2cb8bcf1851165e0138669000609141218b3518be115c9178adf0d72328a228c6bd0d6e114464a8c750b2e472465545978b7a17ac00186650c0e1e84800804f178e0c2c59e825f18a111462f580030d6e03a432685fb08a21e842cb8c1d0b7a181c3358c148b2f0e541c58247049a2c8462282b508ae14960828b8c88a3000c800804f08a2091c1268b21188a0c2c5da4451984a2ec41858b1d04be3052185c03508ae413210cc6b72391068e01f90f8808f1bdc0d140278432115402385cd0006114402685e5004e31b464b830b173e43ec12d8c5c86172d143a09001009e165c5df40278432115422880470b9a01342f2800309aa402c3a787511f861e0c12d80270a0e149462c90fb1731009e02384510432115434e85cd009a179412d900b0e9e3f0c0018c7718c6009c87d84ab174d009e0138323061517962af8551098e1564204869d09fe30f4622839718a5165e122825b184a416c62e445184321154023845108121ad42ac855f187a31e43c682451839114610c84550abe15442e6804d098e011c20486b70d6a156410484510be21e342da8597165e30cc1228c528b2f31141228c2488a3086422a855f0aa2173402684c7008e082462a8c99195e12a422886b70d6a22442da44518bea091461a430b8abe15442638559081213fc6568c7319260e5c760404d8d6a0c3c0264219808e086487885f106161af462a430b8be217d412286bd186908662e6810b17dd011e2e68323008e173422c911f02160a7c5c68218853f0e541c1829e808f173420485590aa2157c594804706162cfc308860b08aa17c42638b3109fe2d0c1cbc4a909aa2bca185c5cd0d6a0c3c877804da1a61a42023c5cd0d6e1ad42a882090ce22cf435e8b430be216d4023830f1daa183c8bf8690808f464c4564003883e011c001804d0b9a3fa4854922b02160c2c35e8b3c86471adc33986348617000c20f8fe90616013402385cd021642a491584250d7a31d2185c003083e3fa4023804d0b9a42a4915810b0d7a321a08ccbe3162e10945ef410b8bde4462026cbe9008e487a001c047083e0e541c1803500060134599821d2196088c2e9810b190231f408c8089053f041c14b411980ae30840dd824b18b5042e02690cb006a2ccc0018057083e0e5c083808917be) (ReplayFast.packedGroup 6 0x19462c6877b1c4d00a61e180288c9b00048664645970a4322311c0511c1117ae1d685ea8c13109467c46079dbe3b4c1228d108bf70d9404545eb85ca0d7c18a45e7902621d4053883e86270c640dc83128bcb1f142f0c7670df117767f692188b5b1b14456452185620dba191c52108fe0c8a2cfc45f09b50fc67d885e716290c8e2d3832307e10ff62c284fe87e30fc42f083fd114a167c3f186cd0fe9167e1f885e107fa22942d6859f0c6a169c00a801b0bca16042c9864d0b0e038c36085dc8bcb16b42cf8635001a006c05d85e510c621c44078625014636b43358d988bcb1b34445881f014635fc3328d7c8bc70b7c60043fd8bc20fc424083fd10f2217c366887e8bc30ff423f887c87e30fc404545dd9072229c32080cd1be90fc61f68015001a0fac290845d08fe12041f880808bb3042c71843f186c606bc10283f1003600540718899106a21744528daf0fe11706129823b1e0d0fc61f683f10b7b1614280452190fa0ff629083fd084e108420f85a70b3e0fac3078e968b770f3488845b99e523b5c13d8d9287fb0fac1fe83ed1d250ff62908421085a0fb41fe8ea28b6f161c2cbc5810b2516562a58f688a430fb4750841f0b4e167c30783eb1d5a108c74a44ef84ea36aa267cf1f084a3c92228cee1085210cc2178f48888f10842138d3e887f10b46a2441b9d2a3a842128cf6881b0f4c7be43fd883e169c2cf860e87ef033415443db87a607fa1cbc6fd0ee612ca197c3ad07b90c8e2cf860a86132d2c7c742b3895e0ff2152c32f211d0a7e08390408497015c835422987621c7a110c5870b250866790920a834700dc329410b821638bc26c8eaa8217135c26a8e3a80a3014470384a91c1d014625684ab1d39013e2648faf0995010e7568e7b04ba3a2a013c60513fd000600090cb00860c2401340438002010c02785d9034615442af84cb220d013e0008027804e112c2268b248087010c00040279fd20002001c1bb010d00060138003009e18840008051021632046388b350b7e2f5c3e6869f0549042e2e6879b165a116488f810b053e086464340518002013c01380030d6e1ad42a8855f041201446348c8107c616fc2e6822121f648bc5cd84cf19122d142578741045216d435c8894845317742f785f10bea321c6468c210c2a19e410386ce8443009c62d802704b63102028c0010f3631240348b25048a092c61440018002013c11080510cce08a41528b208453013c1148050851f015414740518c06009c0288be3054a2c92028c051054a2c8412581c2854b110c8048bee80a3013c2dc802700062cb40288fc30f46181c2f0919721263232110c02704420aca114c0270cce3102110c2210496097c618422180d208a2000c00117ad086601a863f00060e542ac838b1a0e312c0428c2116ee0afc02a82a511da080c06689c88003013c3108219000200d402c84431a1a041414f923708360882000c00104be2ca2125c5590abe18043c28065210a0cd47ec841d087e140a000c2190bbe013c32c85b90c42000c015822904be2c248088b3f1f660f8c2ef8003168a2c440d1824b095200045a182471f822c72125cb31087e13ba114c603164908660138be280a3009c634804f0c42000c2a8855f07be32245a28b9b049606d418384c708a244a2027c027000601446348c830ba631041148c8106462cb401a822305de0864643866104ba316c1ef83071912013c5cd432384523204159c25f1881086633782188453174c191405184120fb43cd805118e232742e98623189230a41228b35006a01642218d0d23d6088a028c2090452188c2e98fcb08860142114cbd70387091c5e9404f8b7a2d141598fc30b2a42ea026c1012081009e027850b004e102400186b5009a11741148c71166a012c1cb85d7061e434c5d18699088e065c255830903861d3462f8ca504923f3c6144397804e08a4638804d009e142c204845d000615442af84c722de328a114c04d04522ca412f8c3c8453009c027850b009a1ad459282290bae0c3c18490d30d3108a6027850b0abe15442638027009a102422e800322de2cfc12f8c5280a32ce412f8c4c809b013c285804d004e2fa4027850b0abe1544263803500060e541c585e30b7608a463b8397210e2f2402885b7081901461148050872f000c3a78fc3168e2e9c028824b83460c1c1fb85d3053e44a2114c04f0a16157c2a884c7081215641cb822902a2135c2808597009e000c2f1824b1832307425483da84530e5c114824b1832097460a424b8496091c61c422984522ec41238bb4845300d41ca838b00aa06bc86080870906041415a80e904522dac2388c2e872f013c2dd85e30a16157c2a884c7000614841cb90870ea21e242e084a9095a31e45cc86790d4e0c741908dd518b216640d145c189ae1564204850b0abe13fc57943978ab21024027850b0abe154426385bb0a4213fc01a839507160e5c2db8bcd09aa165a2dbc05721820ccc0828fd31741165e57f8af30d1612a42568a89060e2e621cbc04f0a16157c2a884c70b7614841cb825d0b2d0e5e2ac84090a16157c27f8c65072e31622cbc5e518a914862f1804f0006424c7e78521210e165a290c04f2126178c00187510ea61e0c3d286070b6e17ec25485208b6f3f3c8498597976e09745da452189ae1b1c29043db83261b42027c04f0c8a))) (q (q (ReplayFast.packedGroup 6 0x2ac65588e66963b2c747424b219f9639ca001c25d00052c765908e67163a094c75e4b259f963aaa590cb211a0211347f44b21963a097c75e4b1d9d0a112c0868fe91a020944733400380063a42589c6731e112b7e25e8ec2956308ec742443d806e10f2547c59908052a0633880e8887b016421e808494fb00147ed4a6386c61aba42fc1fd03f6152c42f4a57801200140c047cd83a61f346f945b1879e0df417482eb0f9a16c2522ce1f031234d2423c8471bbd1e9600087a4942b074464f42b3805e0aca223c429088d210600090ea8f370004867428f80660a3a3a0c5291081116e2bf874085f3116c3cd402d85f200b23fac3870fe91eae02f87aa9427000486b497b88864022195c3cf0655243e5d28bf889b7073426d48ed9fd62dca41cc3b5107123860008f888e770ea439d48a993763452182c001060909861a482608feb0e543fa489d861e0a52442c49b09910d7e1db835e909f16bc2d0897a85470a8c427485b8cd63ae2427cdb31b860a846da484987461fa2418c4a1227d201625b8ffc8f1319bc15c41c39a3209046a24077875e082c1f583cb240601dc83081c28cdb161c0ff43a18d8a22a2190c8ed1afe0956470890f1ae1083e0a884e0803b19b41e4878907420f2c1e68013003a083c1b2817b1092082c418884f100a089c0a98e42841f16cc33683c90b521ab43c483a107960dec10782090622216c1058209109e089c7638eff1dea0c841aa82551c8620140d48d1290b719b41e58849909e0b04424485591521b0c44e47898cda0f2442d43a18cda0e841e688308e8f0b0411382131d8d0e8633683a10796213a1d0c7470cda0f2442d866d077221540e683a08e8f19b41dc870703ee0f2c2d785a90416195415147178c8e034438b43a185c60e84424466d8e8e19b20e1c20b0412070c6248bfb048230520e1c20b0412070c3c48c088cdb212433688a90c5a2212446cd91196e08fc6c447a39152223442a46078c0e1e8c77e823f1a6119b6092866d1f3127267098e19048e38924e2cecd048e3ba2336c3ad10aa16a42d0820904163ffc305820d1092084c7328e5b0cda0b0415b884e911b1a2c4464077841a083c1d7920300ee0e623d1c25104763482005c3af00160834104801920d9106e3d1841a8e1b1c3463d8e6f047e398a4bdc63524052596352907886531a94194495980d6337a48ac1cd12290bee1ad82fa8b3f15cc2cf491588be43fa487c2771ae9209606780cd104923b64708e6504ea39fa470c27b04f2396a194c2e30651237648a88dd11c21894472476385761d8c15a48ad888e34ea453c00f000a02ea0d0c1a1044921fe007800510fd22962ba873683b715ec08f81db07ea1bfc37e87610ee611a42a384b291430f4c3d645e58bca1fa244cc40b08f522561e980db03f522460878f6891170f4c43c487f8b0e207c06b81fc8b9317247dc459f839a167a43ec3b10b0244947b4820510da2caa2d8c2671f920ad47cb85b1052121e62c387ad001a07fa43accc308dd21c603e8079004121b604880390019218e7be885f86f607b242ec36f1ce9213602f8fda81ef03dc7b681de8fc3033422f87e09083161484d47058e0a163241fc09508c500360068f7e9073003460d4835801a302a0b8c00d02e1207e0068c4e9027003460b480f801a300a3fac00d12c91d8e00687628fe300344264631801a18c2324c00d0c911f8e00691808f9b00348a547c7801a2d8a3ddc00d202d16d600685b48043003401047b39fb2168c231443b9fca001421d47b1820a312a3d2c03f219d1e8e3d18cf5084233ca3d1c42f08523a4a3d0c03708011e762ac855f21d248a217bc63d205e132217ac2f505ee282c3128a1285ef18b43138a7c85eb2a0450a8629151d0bce00082f317fe303c17b8b8e85e70bcc17a82f9172d1e6e02b90768f1b17d46ea44bf8d6a175425f478984a608ec61447838c8e190453147538c8e295a3a8c10719911d3601980550352020a3a0c4970a52131a0edc11f03b51b3600683cf04ce0b941588c3703aa37cc8c7802120de46ca346c38d06fe0c42329c00d01621eea2f3ce2d19e2062470245b1801a174c3b1415d801a057404745ad8012411a2d3d2070b4e33e41228e6e8b4f097c1238cec8ab70d8487143f189ba3a821f6c7730ebd003600685ac85470314151432387920c8a1f5c3cb1f510a8e151905686bf02d4148432386be43d2184c3091dba3b8c12d8d0e86130c2469c82511e310c26908824f1a5904661e3883c80571e74015824f04a608ec780402b8d9a08f477d401f837606bc282401b8b7e00aa006c00d0d1a2282006c3230b22003200ac4711b8d00361918119002a14c40064015864606ec045400d8ea60c8c2d385b10d5604648f284850ea2006c00680bb0b1e007c00a874d1f1e07441f881850ab504663a983230b1e12143a8801b001a02ec3a0847f002a020c18485e707da0fac08c86531f1d1d4e45286c111591d460e783230ea2163c7c7475187621d3e1c583dc8b5b16b4436474d87161d1e1c183dc8e8300540478f8f07060e5438ac00105211b3677a82411e2d0c2619185910b1e2d2418446a7875e1f1c89a469f85a635b2206c0db08191a661bf833305691a3636188ac8ca70fb41f586528cf300041ca83830525199e06687c48cc30654700465985ca45ea329c97b1629) (ReplayFast.packedGroup 6 0xc6a15ec3b71ede02bc7b480b70579209620083ff000a437a3f1ccf71d2a1f8c75041f7819a07da40fc5df221520661f183e500da10da409c59b08c51e0618e87808fe31abc00145498a9212ca3f6c6c511551fae2bc88928fc700dc02c80828f9b11cc43d47a9800e100a3d1ca7d08011e3e06881f688e711fc23988a2874316041db8f6f07423da2239c6c908e51e0635786a5000511ce23984810fdd13862ef877909c11df63b884b08e2315f41f183e90966047c40346e3855e206a239c6e308fe11ca23bc5350b2511ce1f183e507ce11cc43788610e22219a239c3e907ca0f9c23b882d1112220c1578641102a11cc0e5857d222d11de1f183e507ce1df45958477018a15ec05184690eb61d9c23a477d87c60f941f38837105e1c462bc86250c82119c815847288ef0abc23b8641103111de1f183e507ce0abc595881d103203142bc862508ee40ac23341f787ca0f9c7ea81f68e1f1b7423946f5a1fa11a2371c8ab08fe120437a86c50dc51bd636088828d9b07341f483e70a22229436646e987d20f9435284e28d9b1de436646e3839a0f8c1f483e70af21ce43ad846708d2189404f88671f7e1b8c372c57d0af22052371c1cd07d20f9c3b786dd07ca0f9c2398475019a19043f546d18d9a1df438781188d9b0fa41f2815509c1069e035835b034d1b2e1d6900e8d27033c06689d08d1f3f4436586539fa21b0c56845c18b822712326c2b511ad1926133837d05d20a4c7cb803b003118c61de822705920a9a2efc3e707d21cda1a9c5df069e0d4c53a45df92960d2c4ab45c5824e0a322daca8b15ea1a2c58145b3807246fc0a345b18b0e05c60b881fe8b5f098c16186e08b530b0c1318b810e3a1cea2d0c4d909aa391a2cac26d0139154e00c8145029602bc6fb4507876e07b2252cea709aa3ac2222ce471c961354724400b80161f321d0c00b10d90e7e005887e85f3002c43842bd8016222a159c00b10f10abe005887c8537002c366428d8016194a006c00b00190a2e00590328513002c41c4171801605c2106c00b103d082e00588128413002c318407780161922039c00b0fc5008600587f0803b002c2da401980160082009c54b03fd002e2d0820b0b66082400c8073003a08341d7801301160d9442788550d26195c14686070f4607ac178800a802721541458073003a0ebc10685af0b52168410580130b66082403b829b016a473482e855305120a7e347824504a2372214dc073003a0ebc427848500150a2e039808b00e600741d79203041a16a42d0820b041200641458855051a1e04682428d836a11ac0838030851701cc106820b00260824145829f1a090a2e2d485a10c1601cc00e83af0ce6480a144c8250fd9083610682090dea007211bc2bd046e3c2c11f8d52846f09641208d1e81530a6c0f34073874221a2025c3d30b0e319c2db4049892e14a4281402f964600fc266402d8fd245dc51640258f0a47f200ac2171069000e74280151d7a2c7474f8003086234042118eab00b210b475a841f005d006e2ca81fe8007006c0018d00803700545978ebc8007005475e802d00063b040128e7300ae006c76180151d7a2fcc5fa85d3006a436c74282230c9a0a34144825d0c023a4475588e1054a11c45d082af1b8d006e74280151d7a2fcc5fa825f048e094c12e8d011ce6399c7488035051a08da001c0151d7a2c7474f8e8504be091c129825d1a0239cc7338e91000636141cf801b15be371a001c3df1d8a015c0018bf317ea0a2c11b8ec30092110c7554049802a3af42ef8003163a3a7c22b829f1d6a061c0d784a90da238ea001c0151d7a000c5978d008007005475e8003005b399c1298e84800700b40128e7300ae005475e8b1d006a3a1412e80031d223ad41ef90d90496042c26680510a0a2b5a017c253000600d4733402d9642009600a8ebd048e3a1200ac0251ce62ac401785ef1d8600b468086f31d5600d422c87b1002900be0168d0108b243c2016c0251ce6091474240259d0a0094733802d04a23402012c025005a34045f98e8501ea03cc6c28dc7007601743cd4025815200b46808b1d1d3e0be4708802f1d0a012c6e38049004a1d2c372807304a210942178e671d56111475a40259d0a00b46808025094a3b02012c02d1a020be470885f5163a3a7c5f985bf004a3ad422a904b1d8a0acc5a2825108ca10947338d851d5600ec032879a809702a40168d01163a3a7c17c8e11005e2fcc02e84bd21da3b0c7558425009601cc3718fc3168a3b145898ec104a2006c7338d8500761e6a054c02d1a020be4708819503123a4482d8e3a805b0be470885f517e6284c73385071b0a16c46e38459160e3b04742827b163a3a7c232802f01521ba4388904b005a3b122d8c5071b0a2c7474f8bf31426399c2e285f505f2384425e8e851d8611645838ec108ca18bc3d48fe720960acc762450780ae11645aa42f985f234042838e6721f6287a17cc5b109a60be422c878f1d6a134408545b18b6243ec73385071a021164125450784a23a12252cb1d1d3e19cc2528f091d6a141c76245b18b62340450fcb311d2116c62d8845909a116c602b8b1f0bea37541e790e306821164019820b00ae17d46ea82e900422c7c5f98a131cce0be475a8b1d1d3e427c06a85b1164a1024210850514ee084c50f4b3184b63a12597c25f1d09)) (q (ReplayFast.packedGroup 6 0x322a3bbc0cd07ee19047c146438f360ae2259c0b70031082e32187c48343068448e820b09650a1e3dc82b68417082c4fc82868e7737e4556471181ce3712143c1a1123a0b24532420b8342247416d8aca80370f4c13383b70672006c143820b041a2f047be401b82be049c00d41df8746077a0d0caff123a1ddc39d81d703420f2c89a87108ef301540c24759806e071a37ac8a7203106860d089fb123a30ec53241a18eb21ddc39d81d7034224741e69161141a3e7405f86f50ebe18f46cd473b936a1d643bb81a11f0e07ac3af873a8eef1b14565477586f6308a3b8c3f508d11dbe29d848a8ebf1d7c5444339876e0ce23afc68b15e51cee0f5873a8eb31b0c57d47558b6a1cee31e8e828e2302fc37a8d748e1f430c5dd46f58dea0294051897c8deb289405089a48c4f18943138a248de304cc05b87d281f7033407d41a183422bfa36cc06d01f1068636281a08d9f1ad47f942bd8b020af20dec1bd0db11b2e0de87868bd706f436744e3876e119a0d0c9670bd6068456544e1a12a05f2196c3cb075e099c196909c83432ba42c189b509c224745dd86f90342138c4fd41a1923a2eec37f876101460f2c2c3820502a244d438f808b017e0eb41a486cb023a35ac0d081490a164532365cb81141d1386574891d17761be47bb87670d96138437846cb923a2eec37c8767014607442c383cd1656081489a80bf16962eb40038097174a1b2c34a8d6b023a475451f46f1a3aa2732374cf6d01f11b9616182630e75076e051851d03b517ae48e85eb159608a44fd80cd05521c2c5748a650dba4752371c44b098d1b46154912101f103ee07d82a88d9b4424369879e8c930ed423345eb8b060abc56545df8afa2d422d8c4e30f21160e26f8afa8a9345dc288c6f909c73ddc1fb44e1978a299226fc6c315fd12ce1698a32896345941188061214911ce1e988a103fe057c10544678b0244947b48039086f0f442d880910f590fb6104864887d3190c0688f8308dd07de22f846f01a2191c3b6402f843a450401741bd83ee06f21f3d14508cd0f960368cc087c30f8427143e3876e26a2191c583092e14ac2654173893e05cc09690a082d705840b5828c81af217c069c0d701a60062143c3d3041607ea107c0d7050d07de36188aa80270f3400990a6837b227c3f683ed07c60fa40fb820f039615dc3788771037a0c8c28784e10a9212cc25881510d4a046c0918687040a20a42f588268647177c3bc87ed07da11cc415820502a21384374851110b21b6c3fe41bd83ee0fb410785770396177c38386f10df21fb423983c7107a06f43fe8b75234621648ac8850837b083c1e381f707da15dc0e585df0e0e20f437887710eaa075c3f683e307d20f94287843709c21524259806902a2056c34e811b02460c8c0de836510ad083e36881f70fda0fb423986e3041e21cc40a850f0b020abc26f882d0d9a1ffa107c6d103ee1fb41f6847307c60fa437281cd07ce1d6c3af87770ee6083c2c082af214e20ac08d850f0965083e3f683ed08e60fa41f288111016143c107820487cf1fb41f183e708ce11a4316809f1f7e20348b0880a8dcb1b443f683e307ce1bc43ad846708d21884316809f1f7e20341d790c722691b8e3f683e307ce222440e8fbf055e027c41b8469039a1bc43ad46d187da15cc44344df8fda0fb41f183e907ca429c1d8811b217e12cc3b887770de2137c0e686a510510c8e3f683ed0fee1fec09183230ff107de0fb88968a930fa41f2881e87db07dc44b87ed07da1524447847303d621ec41a88330da2201a1f6c3ed103515261f686e30fd90fb63f683ed0d8222aa1f6c2f10fde1b9444341f783ee14a444781f707da15242bd85310a160f8c1f48807023e12cc3b881cb0de30fa41f387388a930fb40e581f70a6214a428583e307d20f9c44087ff0aee047c2a443ed910e206c37887ed03ee14a428583e307d20f9c2c08fbf214e027c08d86f50fce15cc23483ed09651bd671487ed1f7e027c15781f70a520bc41f4888f1066212c2b9862912291bc644387cd0fda07dc29885290a160f8c1f386f1100220643ab875d0dea205c7df809f0fd611a237ac3e307ce028c2bd84688de31fb40fb85310a160f8c1f485730dea1dd4259811b08d6206c38886f08deb1f343f681f70a62142c1f183e70eb21d8440c8469013e028c7df87f68de315dc0fb85310a160f8c1f484b3023e2022372c57b0de907de0fb87ec872f16142cb41f78b0a165c0fb8397110e0fa41f386e50de21f5c3ec81cb078e1ce437c878f14be27e43ee46f18dca0fa41f283e705e21bc40e586410e1e1dba378c6c110390e5e58d899f0dca1bc41cb881d0fae1b0417846f18faa1214401439788e60f8c1f486f10fca1fcc3f388b5023e14741cb46f1879a0bc424291610c720f741d681490de2047408f88528de3380c3348e0c83ef221c23983e307ce03b40fb8b2b163603144cf86e50fc6028c23487650de21c0c07c88231796213c40447e381da0f8c1f28811102e1fdc036851d0fc507de37286f510160f1c0fb46f587c60fa41f381cb01461bd2427c84f00da1f5c08f87e6909f204408f88769007200c36088088dcb1b9440e857b11111fb63f6886a89c30fa41f284e0809316140244839882a3f6c2cc800508051f7e0318fd88f1f1e3c3ef48358a2e201a417c5010bfa) (ReplayFast.packedGroup 6 0x25ac360896c871b20dc1c6852a8e5f12cc7b743298e5e0ca23cbc26d003115b62b6887c8ca3102c549458982ae05544ec456d8ca2007c2c5868f09be14542c491cd0ad9185e36189bc8adb162c34783cd065e15b430b458989be14542c5868f0f9a1f640aa85890f2e1f3426f85890fb2162c34786c302322a44384873106521d141e48ab48b131f64361811918fe26f2107c3b7016a083c2c4465190a6007c3ec84df02aa14542b686508fef0b6450d437186e21fa23ddc15702aa23323cbc9bb0a7e38c47b9817e8b13419459b81e70a9604b40698588841f02d41db90650a0e079c1078551025a1eec5bd47158766099c38a8a14862b0e341bf83148e9720f40a5469b9ee624122c4c1fd0f2e042223ccd1d153109ae06d9029112903ee16a91dc803f21f42d8882b003e09ac07d91cd0d861f744de8a5f0fee1bfa00fc26b003e1f32206c80b0d36118a135c0fb0b12103423c40fb8b621f643a5826b003e03ec3e647f78dde2da207dc0a505a603ea3e6c6c314791d2e13587dc8e670f3c80746c7917a029c465426b84d620aa34dc26f056d035606a80d900310bae00082ea8a3f0d6c34d435f84ce147c1af426b84d608a423c451f816a21da135c7d90d861b1c1e3856d04d6120c28f471b82a60efc3fb45d384ce1ed46f985d300021f32363c6c7160911e623c8666837b06f43a5428394be029c1414285875218b452f80a70df21bfc84c87330e360a1244fc2c123b90ab60e5913d074e0ab223cc47910f9225e36386c316090d7e1d880b506be477c3e945bb83ee24c223cc82b08f247342dd470586d6022a2f0c0a5014625fa135c26b0e0a3dcc0a98ab488f320ac36184790b7707dc3ec4479a2c216ec4de8a3d018a117c3238a5f0bc211e2449c0a512dd223e3198bb29117222c23148219042028c05289789043208445f488b8c3a0e6228cd1f90a32256a416c7bb10591a1614f868490cf219c3db4869876e21a217fc3a305fd1e06269878086530f041944889803e0682292c4590a490136029804c90f303b443c4877a13a099c1e58df3075e21da443c67917210ca60ab832885370ecc14d48838ae216323fbc11d241905ce08f8a7080e716240b987f7016202ac069807303f91fde2c481731106035c03980d30fed220e1da813f03cd220650180a514951fde7be83870fee218a43fc0f519e10bae13382ea87db04941f68df2803f007c3ee486f90d6234a346c03500661a346e8486b81a223da433cb4121120ccc28248338292383a3c8cfe912be0a4a00fc82b13f2007a2d8c6c312d9007e41583af003e0f741e680e7075e0f741e483cd0f221edc28587d91ce216c23c8c3af07ba0f241e687d9019a1e4436186bd156a29b41138dd68f231b0c2e18a6c8ccf1b0c5364651878e1c1228fc51f0a89185e361826a8bef219c28245ef819e03344e945cf90de182a295c5cf063109ae4de86511521007e41583af0a56007c2f786170caa09ac14b829310d6022a2a2c6c315c1007e415852b0a8a022c1d790bf0bee25ec00f4545905614ac1d790bf0ccd14ae540882b075e479c31f80e90bee199c044897b0a5632a43378457052a141402a8dce8a57022441591cd20261414285852b15ca1f642a288328ccf3d442d345458b1a1e447bb87670cce15122fbcfa30bee41522d8c5b10b1921f63618af090671f64419895d019e3e0c5e24545978a1514521451b8d8625b428d8af890f7349c0778d9285d708ac175815d073100ee13383af007521e6092863707db18845ad42eb85d608b41f64877860a0a42439c2dd059229aa438c5c7234d21be20785f10a0921b61b583d88c271674309486b86ca46b2434d0230965219e24e86ac90c3125c430885f0105218601b80330991217e02a805913e1104620880668c6b0a5c2e9863490b3371474180f319fd215e17b84ca82f74124453817a80773ef401d82928b83170476c8ef904823cb242ad1af052d05ee8df817a90a745844154851a1ee13fa427c18f19ad212e13383af15423ef20c1c18319ae33c40cc8cf68d07166485c46238ac21a0a257c6231d6612bc74a483d83a63f7a41bd131052920d64538cc890671b0c4a2482f9b9a03840a545d3852e174c14846838abe1a0c1cc482d803212cc04e47d784d21f5a415c58b0d1d0bfe171811d05fd20a606680cf138d190e13383b321ba0a4c6138675114e085c32148278be245d240fc1f711ed17561ff85d511d9207624b84ff00c6414a00ac01505211f8e3f18a009037440c14a481982d216244179042902f2af4051899a807700ec80e4609902e2064211860890333a8c2188cf4902f3a4c74b842b19e520560e99184871f0e3c46288b7023a23f2408c297052a00fc3dd480d876e3da2405c61b10130264231435986b20d4e1a98a98900f0b34530435986a625441ac8a6e900729d4568868b15890bb617685a50e91200632388f68fff153487047fd9236249434588fe8ff716642f8840708b91fe686590e5098d1fde2a7809c8fe7005c24f913e818716ac23180c28fdf02bc0b1c16d02c512ce05784b28fdb01648e147eb88c616ac2d186ac8fcf14cc62b47e5841219e23f1c9f50d16275a0b1c16300311f7636189248fb31b0c50047d7815e02742a785068fab0e8c64247cd854a1b3c03b82b68f1f0044002814a861700cc18547878142))))) (q (q (q (ReplayFast.packedGroup 6 0x7c2fd892c803f24dc2c5868f03ba007c4a3856b0fba00b42d8851b0242069c37b87950b1900b60ee802d111206841e183cb0e8a2c6c289402d803e251c286856b03ba1f7401685b10242069c37b879509bd00b600f894703ba1f741e183cb0e8a185c016839d0f99007e2c5868f078608a400f882b13f20f0a016c3c3213a0d241d781dd1112458485f87d9115e253200fc58b0d1e077401681a1003e185c0ee81a11636111a289c617088f1f343ec81dd0a921f72016c02d0c2e111c2b885130df61e4c26fc5b10a2a1632016c617088e26b40ee80bf0d860e8c01686fb0f26137c3618af10a8a14e43e682ef16be18840178320878720ac333856d0b620bbc2eb83b10786458455590bf0f9a253425887468baf0f0c8b089ad088e185c3e682c904260e8c845913c878715b422387d90b622f1406587070e161bec39183c30f9a45dc4a2861722ce25321e1c1dd075e222485f83c31299144e2b8913d1c4e238226fc5130b19111e0ee87dc87bf034447c43d78dfa1bdc0d3439d8a1a111a1abc05502f908461ce835705b60f5a0efd039225207a20eec93f128224dc0ee808b1055077644b84df003e20ac26f91e5129a0b8c1a482ef1ce21cac30b83a30906077c1088fe9133607744a3811b0a5a00bc26689f90bae471c1ef8f310b4a183c2d341df905639c458d87d90e56185c44f87cd075e27e489a83870522027c0ef86f91eee11bc333489f905647944a6872b0c2e120c2a282e3113e084c4cd89470a5a398433383cb0e3e0dfc4e387851cbe10a42138ceb0f1a398a4e3cfff0ce20ada395c82b05de211c1d8822915561f3444f866689bf24fc26f434d82c645a400c41dd8e56077213fc3a50582084c13183bd05c60d3413f86b90e690f0e1a683c2927f15b4415893f0f02253249fd1e50b612386361893e87870f0c47042479c7e38f41238e4082e721f44e0817283f73f6c891805f03f5271610681fc938304740908996937f413c7ed89b580be04224d4c369038d0a6e1b0829a934b376408448478e8a0e1c423417585c605d24cdc3a323390a6688482989327134c23c4945877a251225ac577096925f68f98c1e8a3314644c9456d830e15b23f9c1d30fe51fee2fe87fa92f304146ec49738de614124b7c2130c0a398a277c4ef137e09e46c644ef9dd613bc79749678d162bc2390c37b237105860b08720804f009c4f749659fde2cea4afc45f1da105d61a6817491eb191c32088f48e3304f438c461f8fea187a09cc13900fa071a449c89312e62702441c78511061d224aec05b2319256e8ff860e91470b4c16d8a1a8d631ac485448838bfe14123bdd00713ed114616e82d31475111e3bd8882887f3d1c4518451088e10fa4aacfd72105254e12d825f1d19213e0c5884e8f2f1e5c7e9426f84de0aea040c0570101254681a8951057121ee43d80f101e632ea2fbc5f70a01254615a8fa71f4a17e43fa46618cc2339a4a0c82b0bf6250400f85fb105525363618ab4928f1b0c57c447580f611d24a2c2630582456a4a1c8dd22bd25062b689668ef71dec8bb493d8b4a467a009c1af036a004a49cc0a30142282a49bc6c3152124d661685ec926300ac8398fe0925f1a94482492d8ada16c206bc3e3166e0ce4093854f01ad24a653287811491249e1e18b7e922b087c8dd88fda2ba449c33a48ed8df6177a470c2e3044e2dd40ad918a82e30f440b8424184823444778824d1da52336004800503090906466824104b23482466cf0d047e355245dceaf19f6065c70648b39c1237f40c88cd6906f010420147cf800e2d3235fc0b317250a667f58298864f0b8c35f87cf064d20662cc8fa5180d1efe03081c48ee3214c7ec472185d204ac75f471980fe14e40e3420b874e18a4053820b1f8a455a372c26f1f591a5e3df83468c6320648b945cf8d5e329c001416787a2059a06bc0b501a6035c0b2882c8b77173c308452b8d2e3fd223ac07500310f16296909a86e7117c621902b17010a9e35289508507166c307427d8a5227c212ac57308be1dc207bc52b12d222c407b89f912ba12148b08255126a0f1c13e892d07560a0c64288b285071c3c45c427d917624bc4a28bc501961c1c38586fb0e461fa44248373129a3dcc318895284ab0ebc7148fbf055e027c89a8387126a039c45c845f07ee033438586d108fe1b743c891d508ea36e4212894081ef257449e88b112d214ac07b8229119a20dc05f88b904fa24b449a8b2b018a297c37f8761074e15ec2f284a70c7e1af4310825508fe000c8f8867484fb233407b822911720f1c49683a7190903de4ae88cd11c224f42dd8837117224b44a18a5f0df21c841d3857b078a098c161828304fa18b449b8b2b018a03dc11f82a68b7707c42dd88b912862f1438386fb0e32297c372892e91c3233415785bb128616bc45c45bb8b7624e2466c65705e1132e2bf84ca9197089c662435186a22542458c8b112ad09b61bf826d180922de6f185ec91631b144b6484d909a1052457c2e312c922b62fa82b8851b0ed45b8812d051a07b2425d025159a378c425427d814e09f452f420f80e6083a455c57b0c52029c52f9145094d198e42d86632395216e42d8e808533441c14c484d909a214a451cf4708a222b243ec92912aa048c4a348538bf23f2c15c4837906e02940518926906f22bc05388b08a57) (q (ReplayFast.packedGroup 6 0x218a3f5c32f0e0913e627c87eb0acd206e7f5881a84172cac06291cd121a458410589138d822bc2105c6c11136082c4de490d8e5a24263608a6c88ef0f1c90443d7823a0f5c11241f58afe11da0d2c3c7034a07d2481ca3b11371b0451e47bf9baa1efc3a442138ad6084c01048218a72473429141d9823a076444d4661904202844c140ef99f635fc0778dc0832b179c67081951bf9066648186610336066466a490399c639240cb8dfe91e327fc500862513e5055e0aa815713bd0576478815c91e72e2458a8189175105760ea81d101c601740298b1517aa09145e84125811e05741c98381024a18841498b5291e30364081808e86230e44000831091c30d3c171868b15a5231e4be86c2913f3a3c67d81951c19226e171811d2379114e2d482270f25101622980370809149e0cc8526912f16148a7473f885a3eec39f48899d5a135c75140e199de03b473485a7047e396c8d68b3301c23b3a157c2af0695007e00f89ae81ef007c07b45b5803e16d243fc01f126521be00f89749097007c7c54527803e149a415c01f12751fde00f88f28feb007c50347ef803e273a3f3c01f11351f7600f8aec8fb3007c48447d7803e2baa3e6c01f12251ede00f8a468f2b007c54f4793803e2a523c0c01f12c11dd600f8ac08edf007c5184755803e27723a3c01f13a91cf600f89e48e57007c55d4723803e284238ac01f14f51c4600f89488def007c54146f1803e29ca370c01f12551b0e00f89688ccf007c50b4651803e28e230bc01f1385175e00f8a268b9f007c4d345b1803e262a2d7c01f118d16a600f8a4e82d7007c5804161a0e204dc0b08537015605ac23a81be8b3f26048ea89908203001400880a98152141a048c53b038900c6048810100610bae3108633024a0baa2c6c8a716a915c603b87f505750ace2c387ad16c20aca2b6c6b50d6e00722a3ce7510fe35da2a2c37b218d04d600f81348a47007c4db4473803e3a2c6788e2d038a064407b43f18b022dc2085c10b07e2000a223c68f082312142c5431f802606848b9831f22a90a06009828103410f862b887f7159d0eee00f8754869b3c5478b8f13085a007c78a8f171e26385439f84ab0a450ce600f8ada84830d2c4fc801303420a04244824106720d2c378801303422c6c1db91670f6e184c1119135070a0e1c14880af02c60d3403c80e70821090600f833906961bc400981a103d614cc8b3863d0b6a45ac3098223215200ac0dd824086730d2c378801303422c6c1f08339024e0eec00981a10fce12221f0c013034214cc24443bb8032039c3eb433986720edc7b481e70fde1ffa1cbcb7900390d2e00981a10d1e0a06298839682b7007c557401380263e1c0654013802608a40ad417595221b04546415b8036072453a404b8b0e11ca00dc013045215b400984d305021abc0ba847f02b6006c2c383d303fe28342db804b03f606b43cf809f07761b1455a8ae106961a942058f4087772b4450d8abd1006257a0adc15b0d8a28042a28ab482b72a644c9890b13d22adc0ad80cd081627b40f9854707c105d60ba83bb0d922acc2a289fe8777134c22342818ada1b6c1dd86c50ada004c2c5847f0db60eec485858d1f9a286c55e821305a60a022c6c4d3109a2adc205863d10063aa21ddca01124a2b44108c3c707763ddc39e82108b17162c36286c1159d162e58286c915a115ce5828ae112de28f2136c26704d915c616f82d7147515b600f84d30b9e459c347428197021c74140456b803e28da2a2c34b115d14e600f89fc8027004c29c8f87148214e47c380130a8a0abc1d889d7217e1c5c53745458ad61b142a2456b8a72004c7c38a908a8b14e47c3801314e914e600981b98042032e00f8135123d008600f8a8a8027032c00980210b02161c0dc85b7035a0dde82881ff063f0dec5ec41b98b02161c3cf87751ed1008606583770026160415786db0b0e0bbc1db80211f9a0ce47b4800f02ca271402e805f0d8a134c357863d1006264c7888e571eba135c7b1853b0372194418f8f448027007c06582ef09a61a3c8b08c0d076207ac5318363002618f42da839d09622aac6ad8f11047e3bca1bbca6d124a14e41bb8a3d0b5e2bc21bbc2cd1f9a2bc41bb8af88a73143406586db09a61abc157853886ef12442b991d50dc2117c3b483770e6d05d63b785b68197032c36281748197032c0f5854513ea05d406581eb0a8a15ac469454581960ec485f81eb0a8a298438b8aa68a8b05d406581eb076242fc2a2856b85de18f4073868b0bde37122a2c4d30d5e0bbc31e892f0a8a23c438b89028a8b039c345886b1bf5032e4f481750196242c2a28a528a930b0c50c4545957a16a450d40cb9f9a242c177863d1006294c06587108a73264c0014513803e299a1cec01f194d053e00f814e82eb29b45008175124a032c623417594da144c1d8850d01ce42fc1ce89e30c8e05d21cec39d076242fc23581eb09a61abc04581ab0a722a942cf8aa88a73056c3528db08a37007c57a4515803e247a289c9eb121a295455f85131f9a16bc50e4513957e167c563450d803e2c0a26fc37b03fd005613383b3002a1c52223c9930fe10f7e32089b887871e044f042eb84ce0f3c367807704ce0f3c3678fa9045a0bac1048292873b03341ef41138226052a0eec2671095069e82f85de805b17bc437401f9056) (ReplayFast.packedGroup 6 0x7e00f86e10e22048c3c0401f803e1bdc2d8426f8e8220747c642659c520d2a108c4630c3609ba0f9c403124610020b1c0ad0ad505661d791b120c2171c14340b39e62169a056c211015a211c28a40ad842214541d7871f0a260ebc85f815b075e0f741dc838701160d941a4916110de42fc29187e70a72008428683ab0afa1b7c323871701a20b8c113851b0b0614b43eb845f015a1884193869d0d421a8c059918b03e502ce17180d102a20564282840908fa1da43e086d50e6e1aec13284950d121b2a056c4970a5a0e1c2a28293016602b43fc822302c6184c3ff437395421512108c21113f2144a108d1610422143429c870f0fad08461088515108e148a108c0ed026a0904291401b83b61f8c0ba91cd0036061c0a4821106e626c2108d1cd01da04841f341db82ea16d4108801b03b61a2c1f289bd0746144472a43e583e23efc11485ef013e0fdc38586ef0db211fc57041db8422006c0c381f10b6a0dcc1f289b08037076c00d896283b705d434581db12d908460ba821110050f964b180ed08d63efc11480e70bde11fc3c7875107ca2b621b9caf906e6258c076817503ae15f408e8b5102921be47bb86c510060f9c1fb87e287cf458405f89651ad50dce00d88030d8a2be200dc17515f216d41b987e300361d7c2c285310b2e2b8c4d88255878e1f5200dc0ed003609544d8437388fe2b6458d916116562bcc51780c506e62b8a12ac2550e0e1bec4248ae284ab2dd48f28aa683b716d437285b502ea1a2c076825503b626f212ac58100361f4457f41db8b6a11fc0ba868b15c2468c37f876112ce028c12a41758b6a2a44542857502ea1ae40ed898d0f9a23fc23f8a7914fe0fd422f83e71775076e0ba85b5090a16d42c08a910392200c0ed87d100261d7a0edc94b02ea2a142da848508fe23fc53f8a7903b60fd4036898d08d63efc8e682290d9a1e3c4178cc90fc6033466547cd8b6a12140ba46e5890a1ff2361ca8d160a1a2c57b46978a6206fa135c3cb04d5193e0738db5019a14e230bc2c90a25029607680a48bbf151415a4573826a008223bc2db0ca5026e04d839888d302fc6ba80a58bc202942eb42ff9f6e0bfa1f5c617239a25fa0d3c1a708dd0dd622f8468854f214c20c4287908a0faa10fc95512a1086632782a6825737e455940d980160f2c3a289f907ba0dfc14380d9043204ac09d80d51fa603044d2421993f20f2c04583dd050e03642428639090218441979129036a0dfc3a286d323da1f6c1a382190ae5036604583cb07ba0a1c1bf832f13f2002c1ba9029035e03642408485068e040c308863908ee08641e58819043e15ce1908a2088ef12143968477133e233440c840286eb0f2c1ee828706fe27e40058481090a25e43088639037e14c429b884d06ea086423bc81907fd0dd624084850c220f2c00583dd06fe25e4178832f13f2169c6158a7901f628821a3cfd71fb10a1e1e5800b0fd5086610c82f10cd619a47ac8f4d084a354a06dc6c11401002e1e58f730016036c8f2874501160f7419a833706fe0e041c182b7050e161424287b8850f0ad408282b7056a202c16a80f7032e121415b82b510160a1c27385910acd0b560a484b922990a962ce921a850b24f43de424b856a1b9415c42158ada203a06dc6990452036c2868f7323ca1a5c4fc852310de15f42b5853904261b0c1e3828481b70d24045400b81b6002c28640db85e2120432b80db0796022c1b18f730c222a445708605042a0ec41af8aab0ae50856570896d00e226f408e8e0b19f200cc12584d1042a0d1a06dcf7301160d8c49582d501ee1cb4242899f0afa1b0454689ff08ee2bf2005c08b06c60f3c36180db1ee60084360892b0bbe1be47bb8539078e253c1548151018a1f342d7816b01160d24495857d1ee600840e5800b0ad6084c142d1c506ea0a143eb400b845a0f3c13383af00161b3c3f282a485ab24ac045893305aa146c7b985b50c7a075c1b18149023e383a16ac9331ee6022c31e892b03ae0d8c0a482d5126e047470749378c7a383c08f8a8485ab12147b989f90c7224dc54682f51cfe0b5448149378d161b0457b493381160d8c07b492b845224ac36089b892571214495492d927a412a495c2290a451f3604583631ee63dd406c85ae8d2f3dcc01045af879e1a5a052c0a50f9a029c2d740a5814a02842e7492792421b24485417382e627044c3491f823a04844d84895814e237a425ccc921a10e862c083a118091fde84885928fb30d7448541158a521d0408a89f08def047c37b473f89561cfa35fcab90146265a1c6c84b0fb20b1c3fb421787661afc10b838d05211716360850c81b7036c2e28894849b0934782823f1dc9093612c824d1d9524367588cfd032238da459c36f0a3e179a2d0c5a11e81218e26a84d71ca5062671a818919f51c4e38988f283130624706463586ba0d5454c4197916618d40c481971c6118d667b818d19c1136e4f38aef08be26642bd8ac909b62942230c0d320a109a6068876d124d027613480ad013a118431a477da2e21df23a9c5991821052e24b849f02951a6644a80db079a1716045869907b9133e26792171a51133e267842f08523c72167d1d9059e3c942198f26859f10a42158f2c84170b3c19c820b156d0b3e19c890d059e1cb432b80e90ea63a021cfc39f0b0e16042e2813301a6))) (q (q (ReplayFast.packedGroup 6 0x298c1a2904f0b8e0b2c00143458bb20bc2165c6110e7639f416580d914c907ce245804f804e06d412381af06c606ec242863503e6164c2aa854f209e013a0f9c027048e06ec0d78635209e06d424283630a9a153c027c04f0341068e1c391b50a89013e36f86b10215009e12381b506d2013c0f98369009e00dc013808500b206bc0dd81a10dc2042a013c027090a091a027c027048e12140da81bb048e013c2bf91892159013e1b481a3009e091c0d781bb036a0d141b084750fa210d223ac1b50376013c0d1834506c20da412381af0bc610d60d0904f0d5e042a1b4c02708fe091a1a2c63d00a227d20d1c027048e06bc8288435099a035623f8c4a804f091c0d780d5004e414421a84cd1895009e06a8b0f009e091c0d781bb036a009c7058ead0346133c4fd836909b20d1400141a3804e27d425684ab1d76068c74b434b8ffe1f42028c051095d035612381af0376160c03f81af0376068406a82238886042a06ac6af161e0d84849807d054a01d61118ffe809f0d2c2ca861106961654245834b0d3200dc12381bb036a01d408387a108063fa402785990aba126c23a80d5046a3ffa34cc6990b2a0d2c30846998d320d2c0dd904f0dbf1b7c7518ead08423a5a2cac6e506961a640d781bb0b2a413c13c810a8dcb0d2c34c904f035e06ec2ca836902161b7c01b86e1854a100a2cac6990b2a2b2a0f9c03703e51b7e36f8427085a3a4a36fcea108463a522cac247090a165436289248d330d2c12381af037618d22cac34b048e06bc0dd85950c6b1f442f1c54d0ffe450c2de45c19b7a36ec2108db88b2b03b40d0834b03e2413c7ca80cd081636ea1a5c24708fe01fc1a589270b821654034834b00fe249c2e085e313711706034807f124e1704364837115dd17062e08ace89b33ab426c8e328b8301a403f892705ba0f1c5fe4595932a1ddc4cc43718146033407c86eb0dda3ddc37d83711739160e2c29037088631ba2a7c0370802013e2bf804e864f153c19340d581aa1652267c585099e27c21a5c247069606d4083879e8a3729341648906899b06bc12384350b0e07fc1e98c2d20a110d6082905086e70e1c1bd837286d322247194279854a42a2123c24706c61a3a123c1bb06d2145403f868f015a0d948398435048e18f42da82130b06146c2878eec848f10d41b485150d1e0d94056807b00fe06bc0dd81b50c6a133413c85c1021a091a2e0c07f209d09e60da81bb099a01ec03f8a8f1ba9091e83985c1048e109c2b587c3020e09da123d073020e1a6458c8213048e363c7778edb09ae09e43b746999e4e3c1411d8ee48c6b1a3c056836520e60da428a893d1baa01fc302c92d1ffd10d61b4851500fe10d41fc81af037625ca21ac3690a2a06bc0dd807511061a3c1b280ad20e63ffa1b4c369015a16e41b280ad20e6107e1098e5a86d304d41b443fb883e0fea050c435014110be21780a08bb31814050443188620282216c42d014101be03780a08a2f145c050450f8a1e0282215c42b014110a621480a0884f109c0504425884a0282211c4230141108621080a0886710cc05045c78bb21a621d1cfd70b8d0ace076863483b30e8c0ec414182820aca080c3b7020105ce0b9887c8d430334435444f889e1a8208ac5850229147e884881a873f061c28f4127824e0e7a223c3d5088d0abe07682ae8db303b41a5431187060c42202c5cb0809103604c840c8ba70f3c2e946d58d8a2bc2365c6c514d917f62e58836899f15fc02484971ef617f42648fd9000a3eba167c0a1099e3fe4167464f8c9e1452168c2d1058e1fd2363d053092e214228ec51d01411a8e291853902b61c6c01045d990c6393c26e8f608217042c2ec46a181ee14dc7fc439984ce0ebc1e583988d3339347a984d91eb51a2644585668cc316143fb406d80da0282328c899014118d633085e11409155e0eb8820883b18040328585083914b629685568c370b5c90045e785b6179a304c2d305b628622f3c2dd0592294220dc6af0256000a0cac0551f8e1ebc0be418d838e060c07b4129831a04a40ca43e5837e0f920ccc6410f9106360cc8a45031a064466c419388360282075c017002203aa0c5c6c913d104a60c58193031e336a04ec03500b2413c2f383b3010a021c0948485013a00622f3c4190b3246aa2e3d03521060ad2205c40b014116e6169856a8b6315f42bd87dc85d7099c31982eb01ba1d8a1ebc97f0e4619441eb882a82ef0f4c7eb8347109a0c6c0bb4173830e05ca2bac92f123909de2dc85751b1609dc6d3457584ea09e47734467924a1b1448543518c6a0d444ab407180e20282135c46704d60dfc85b426b88ce1a6413544a78c120282233c72d0d1d10fe21f80a087eb0fd4050426f8a5216147d1826e87f3184c85443e9814644aa1d0cdb5074238aa19cc6690cca39f2105c46706ce33c2050c3f9041602844d091cd045227bc52c83f70e161b748ea8ad481430284510916113de0f1c57083ab0416321456a40a195c215f410580a115aa18b425387650e06208a105c9110aea082c4f7833901b229641f48ad48aeb0bc419c4557918217844c4452d927223621f3c4150b4a168c1f345119e3e374c2778b271e5d125644986c711a111f62f089a30142288a1f3cfdb001e004441843e5832e03da1adc5e7109e0652193c5570b250a1e1ae835b0de1) (ReplayFast.packedGroup 6 0x19cc0768f951a1a341c3c4829b04690c56076804b1f2a030c14a8d0d1a0e0da414d85c083630d1407683151fd203b414a81b10f850e8e3da837b1f910d1658c83171fd20a5218bc0ed062b0c54467426f862e076c061826f068a0a7e14f80f307450d161a2826f01861e3436f43a39b960a7c21480f51ac90d16137831703b609ec06a86d9009603b4245834501e20a6c15c8d7306d31e2413385de868b030c2e0429f9b960cfc0788ccd0842332a137c31704f60354061804b0f0a09bc14d829f092e413c88786d6853f09ec06a80c3062e09bc025829b0f0a15fc26484c7061e225c827829e84df1e143b8884d0572161422d881d0cf609ba18bc27b0afe076c31b804b01da0c5c3c2911b00be039c7ed80e31fba161424b80970ace0e2c15b4317818a076c06a80c3009603b47ca82db00de0c5c19f80a315790cfe65c8cbb084232f218bc6d900de25c440b86d0862b0b4c304806f06e225fa186c611094d076e06a86d9009603b437a80d50db203b42c681da846b08d46f48ded084637c211ac2351bce10b46f742358842109c6f5422184420fd416d8a4a83b708d406a86d90186012c07688a703b50be616d80cd05ba279a0edc29b0ee203cc07680bf03b633dc172ccf5084233ca14dc2db105108d606a86d9018603b466088a7046a090e121842f085210cc6f38fe31bd5090e6f48431084a37c47f18dec846b44043a185991fb208d46f8842b1bd908d621484331bdd08ce21784330c2237aa0edc2670f22229c1bd8fd281ab0354439827b01aa012c076808b06ca009c07381db133e0be20edc63d0036216206ac08b13f2009c13d83cb1f3a030c0ed81bf01aa00bc11a893d1fee267c13d8f9d046611fc30242358afe462426540d583b6009c1e58f9d0c7a0354061804b01da33fc42c80f518d640646c141db804e08a41e58f9d01da06ac11a81db0c7a33fc42c80f51076360a0edc1ab04f6030c07681da846b09ec1e580c301da076c06a42338d5e08cc00141db87961c7c4cf837f03421abc1d1810a81ab3e7402587e305ba076c36140c3818614ec13d40c384f6030c06a808a84670b7409540d5818614dc0dd836500960b74037863d19fe035436140138026068210ed135075e0e1c42a41b38546144a0d6c03d2039045e6dd842b1b7d030e061827b0a62045c03781ad19e20d841a241ad84ba090c1278cf919da43cc675411784f614dc08b80c302c601bc67f411784f614c429b80c30096045c1a2863d06c247dc8258317035a06cc186903a83670b9407691130cb206c66f18ece822f14dc31e86d90a6214dc061804b036247dc82581b306c21ef41d982e501da039c76788790b22163c45391c1231e08d400c8343067e02541c58116836747dc11985a6836314c429b91f7036206cc0d6831105360d120d8c531068a0a6c2ad86b50d55030e07681b7036206ec13d85370a621b6410e8311062a47dc18b868d010a003c45386370b22163c1b485e7111e030c348436985620d1218bc0ed11ae0d143de855a862b03b418b8315171a341c1b4837b076619321b4d1490689087613d86d90a6e012c076863d02c608747ca8dc4843b03b4078858d1b05058e16d880281ab076c3f1404b843a0e9c0b1804b01da0da406a8b2a86d310ec1b4816281ab30b406a443b874e058c10e917300a6012c0768c2d08fe0212110c0ed100e146a10ec21d0876058c36d8587009614c463383cd086908760b183a70db6012c0768a0d08fe08842a68631086a439c8b08b2b096218f4616821d0036181a21dc16301160da42988fb4886b1abc4948003059a11e21ecccf701ea35ea1d3c04b10e50be6164892882c7185c025c3a7009605ac16c82df02c5012e1e991550db6012c1a242af8dbe01043ac404b87a6012c00488a101ba161c0ff91550db60abc1d380ed086a14ec17c89f9017e0f6421d895506fe0f721eccf9d224e112c02281ab07b20dfc40c90b3145110ee07680bf0c7211745918321120510d61e991550b0e0e9c0fd861108a2099c84e83af18ce1e4436f43a787a609ec1d3847f01163e740138a0d0c7a01bc00d8cfe874f09ec1e9915506d31b6c1a2c6af00060b6c23c42e185b60b74561427b85b60b4c0b1c1630ca508fe13d8cef1f96396c21d842f047e3bda13dce790852108469285cb04f619cc573427b9cf210a42108d252202396c6968295085210846929101196e09ec30882e11a5e15ac8808cb70b9612142018965000e001423885b701c6331a17bd05b03190b2e10c8002848f11141238f3d09ba3d0a123c4d70b4106466788e8b032238b20dac62d0af206d438e8074844718f470740b98b5a02e427041f3924a245c464891b22a6238a0dac3a722c5048e2ee9147207501d6053862d08d901262a28fc8804f01d4024807f004e06bc0dd81a114c6088a03ac247004e012423f807900fa0d940d783630376220c09186130b7601d2091c4430a09013e0fa844d0aaa42b2024c027048e013c30881f3059617641b281b5037606bc02481230c7a05d475d4123837606bc1b281b5009211ac3608123137901262bf8f7b092e0bdc024412395f2048c70542cb804e091c0f9804f0c2206d40d781bb0596450c2de854d0fa10b2e23589b906ca2a342c2836320a6141431e86c315ee1e1409189c883e7009c0278611048e06bc1b181bb03e6)) (q (ReplayFast.packedGroup 6 0x178c0e240f38a96153407940f99ee61a3a07ac77507ea1caa079d01f09fd03c608e857281bf15ec52f914500e9007e31e801f0292388a064c647019e478c3b58650818f099c1e782b10e9502061e58267075e4094566815d1bc63e5c148830514b50136244801b890611fc00d804d0196020406480c7226e1c12064c04d045201348e6847f0906006c32740c788d21452040c04d08fe02b424180cb0036145423481eb077500ee10483968037120c23f85150b72006c01d848308fe020489b838c8103032c13383cf1f923ea428a827b01ee27e40118287159a378c040836f0a8d006e00d848308fe14541ea8476803711fc24180cb0192143401d851501be006c063879508be03c43db80f3240a199a078c47f018e032406f91cd0eaa07dc3ca40c7818e03c2079d1cd01e5031e241847f0076143406481d701be473400d851504f603dc1a782e3074a032c0638153201a0efc38387090e521cc417e823b0649006e00d847f02b5006e00d80f188fe120c0dc401b8192037c8e6847f0906145413d80f70036068429c834f115d031e28a80c701e203ce1e581dc8037120c23f851504f603dc1a780c90036037a078c2d307d5006e34391cd08fe120c06585150a72006c0a983bf064601ac08d819c81bf11fc32940c988fe1a3c241847f0a2a09ec06480cb079a037c1d7886c81bf120c23f85150ae614342b780a501be03c43b287031046148a078c48308fe14545c0856a81bf029413d80f70f2a175c2e782e30782076413982ac8193120c23f8515019614e401087d704aa148a05dc6a30a1900ee31f848308fe145401d80ba818f0b243f740bb8a721f5c22f80ba8077013431f848308fe00ec28681f10a2a144c067857310421f5c1d285e4807701348e681f1090611fc28a827b01ee00ec286856f0ae6056c41087d7023a028c11282ff08be1bfc35c913a807701348e6847f0906145443c866f0b720ebc33c909d04ce00ec19540bb819a1db41fb404d88fe1a3a011c2db05a6286c16d84770046128c07a80150096074415e804d053e037c4ce82b10292261c0b9868b0946088a026c2db15a203d40e88015009a008c251847701ea02ec45a87030f960eac2bb82db002a031c0b186ba818f22d437e8773057a03b435c84b50342408406288b50dfe1bbc035881701f102ee02580f680470b6c329822105b6012c4ab80f51146099c2c38015004605dc05d817904f902ee076806b0342005407a80c704ce05dc076804b0175031e0e8804d8562037c2c54023802a45e400a80f501e2228c03582dd05b6012c07681a108fe219402680230afa072c29a857f057a161c1e881d115de028c5dd845f0df21bfc39c86ef0ec2123c07c8375210203141f98679040642b41588694804715f40e5802315de028c5dd845f0df21bfc39c86ef0ec2124c07c83e906ea0324063862b037a0fea06fc3d107061ad406f40f185b62b4206ec06d01b9037e175867881bb102c6a140bb81120dbc1cf840b1a6501361f082bd053d0056078847708fe179c1f08267002a01342c38232809b06c41b680f108ee06c423f801505f20d446db401583620db4078847708fe179c1f081b101ee03b405d819101e60f4c06f80dd002a013480e80390cda295c2978182832302ec078847708fe179c1f08267036203dc07682bd191e401c8a89133040e064422a895319e1081e0d88350817703c423b847f0bce0f8413381b101da081c05d8de3200e454489980f3076e2b7425980f708e60d6c29a878e81e703c40798476817706c410380f108ee11fc1f085e7057a0f4c06f80dd01750a7e16e89988177161c07b80ed03fe02ec52b852f053e151c01c8182817703b489980bb0a8d0a7e22c8dcf1d1a094c72e40f381da1bd407941b184f603c423f81b083b72b1c4cb86bf07561ba43f440f181e20db40ed429b8bc235ca137c3f519e508d687686710571088616d8ac483b703c407b806d0442076c678423387a640a4101422181e20d42103c2db06a5076e07680f1011106c616e82db159d03d616d82c914a503ce23f83e10bce0b6c16e89e713322a5c57783bf201a3214383839b0eba3e5c31083e881e308d402580c301aa1b640ed81b104de03b411982e50ce219cc07980f501e2088414f80e7234a081c69e8d4f08ca18242a28fa8840f030c0ed829f234a33cc2108d471a92346431785bf0c2a081c2f487a70bd61af433b901b1a9508863c290ed0572334c6658cc50542088207ac0f3067e1e1487682b9053632c2079c0f501e60b8421783a321da358a170c0f51ace368487682e085cb06c417280f5074e0c5c18743a7885e10cc6d142e583620b941a2c7850b4d0b961a2830f1a7a108c6a142338096030c06a86d903b606c413782e504650d161a283a3074d0d16213842106890e9e69d842d1a890b961f080c310e218342f983d905ca0e8e07a842f0852367a170c4251b4908ce07682f9036208cc8038de305c20f6218bc0f508623682187cda901ea3532170c3e10bce099c1708317068a10bc25584a919ba35540a6830f1f210d1669f80f51b450c5e2198315885a33ca119cdcb04660a9e665842d19a108d602580c301aa1b640ed81b101da3e5411a85e705f20a9c2e042358096035436c831701da012c7ca80270186035436c81db03620c543378673046a0e8c5d0802a846b) (ReplayFast.packedGroup 6 0x1d140108523034e14e2005c0bb015602b4242800b016203dc13183a90c8e1f5c2bc845f016a14e441083cd039601d4197875b06f20082058c3bd063a098c1d4808b0bf60d2401080b105c6148c0f585570b6a073410987348177121405680ab0176117c3eb40bb8a2608a429180df0fad02d60a982688163072c058871504fe1e52058c26308be0b040da40ad890a1432055c4850ad6002e00580f08153097475140a580e233ac67c825319dd021e20184a68017021c242800b003e02c2005c0a5075e1214056801b001602d41af81e70152040483a8108801702b407b80ab001602ea055c0ad01ee144c05580ba81a70ebc133919507960c143da40a58036021c7e580a4816309ac25840a59ee60ebc4fc832f228e2e841c38791094d021e24280f90162041408380f1010e0cbc0528544810f03c41d78485015a021c058810701f2068c7cf836b0a2602ae093812c814b19bc0d940878162041c242801b076e029401187c723de2cdc01984d1010e15342a5805902021a3c0558f730a321404357839d10fe3942058c0f90036121406980f700e202c405a802301d6485405587d3021214640548d291a3619cc32240eb81f2121428980b1016a006c06980f700e2121407581231a260b1c37881ef0a3e03d468b4123890a006c06980f70162008c17282c702461cf2075c0b1004602d406980f905de0424054c3b7016a1f3c07580a882470b1c395845f054221d2058c485003603e40698123016204fc242822702b504fe00d80d301ee01c467640b181ee01c400f8127025a3dcc67782c7016104b600f871503ee1d1a093c01f0a4603dc2d88b510df23ddc23785388247121428980f981f20414083836881f3169c33986711f520ae4081854481e3121434740d3890a02b434740cb88e236e2058c5a90e5607dc39e40ab815a150a052c10703cd00be7c38240803f1a3c8f2868f226e02ac065801f0a2a084c2dc8e5a803f1a3c8e680ab0a2a007c81c9129005e142c07b80a507ae03c434f40ab8d1e3dcc13585130b8a05ac8b089150ad60b0420f401f829e03e401180ab22f2007a055c68f217e0d8c1be804d04d6059a00fc5b50a7e231c00f409b8aea000a031c09b0d11014e34d85151f0e03dc031815300a6245c22f822904d223da039c9210d822492031d1cd11a5014e114880080474734011817104ca161c2c0831f024e1e7c7b480b10156083426f402382e2008c1da80f7239a44941f88649025a04fc029820300e638a40698461044a06540308481090a145c031836d0dce2fdc8778d0a80c7008c02983f1027e04b4069807308c20654240820300c626ec2a082ce80a7008c1f8812d0c920ed489280f7239a014c091819b057a12cc05781df20a203148b281fb1cea33bc0c783a083bf014c8e6806103be07ee00a87d91cd6091467841dfa39a0d4473a419b8246014c01183f1027e19241da91250b0203dc8e681cf04160b2405e890f1cea2f5c677809503363daa091c0230c920ac206bc01b0919008e07b91cd01ae008c09140d781ae03dc8e6812386de0b4c73a40d781ae077c09181fb0a29082e46b86b3114107ee04f91cd04a2096c0fd80b7044507ee12d8251086e0d9c4a98b331cb9048e0ef806901ae473405a826b016240e40fd8437024507ee13581fa83bf035c0ef80b504d6082c0fdc2d103f5082e05a9039016209ac8e68437020e048e1b3812283bf03dc8e6851500a6077c1db84e304160d741a941df8a2a014c2c080d7239a40e453488d7059233ac45083d304da474c16d8347094e0a3415b905b049e33c206bd1cd01ae0a1c7b7858100a6077c170820f05d632d4675827511ca1b1446d42eb81ee0b6c038420f85c20a1c7b780d70592014c67789430f3e44941bd810f041e39dc00d842f084a39ec20b8e7885c30a1c06b805301ee47340118fa0850f473407b828701ae1454011885c81af03dc8e6826b05c2035c14381fb05a22172172c07119dd0b8624291cd0b150b6e2c088a303be0dbc23f863911ba0c22169d1cd073d0b262c0858706ed0b166928d27084634aa147c36f11620e7c0388d22841f3fc425d814080a7014c02a828f20821e7a029c58720a207fc029837b20b907ee8e6865282e3473434740d7876e47bc1f18b37016a035c2a5856901ee083c3c791d1058a17140b583d122f205c4004803300822044339801b0a7a07ec21f42c5841e09ac06b80b507c647bc8e6850d0f1e08c41b3828702360b1436287750de2114c34583a511c23c0c310889c858b1b143c942b1a39a0db2078c0f10a450ab62148427084233bc73e810d1ced0a7e30d8548851b19c4245427384e619c4587427392f609cc13ec01b0902053a139ce991d6e108c752409d8832166404e911c84ab1894571423f998e376c2128ddc847708fc2888d9484670f742c542258b022cdc11282330d8228d2119c2250cae160459b8639046603a43c18aff0c4e3cdc1628a648467036456586c9044b121457e422386de476a110c837098a081e2cc8813001e3f62101c5810519076621f87c3037106f65f28bdd085e06420dcc1b9037a109c2158d4e837b351c2198f548373354c7af84291eb106c667d8e99084a3a9204dc09b0acd047e543811f131d067667b842719e9064667c831519ed05e636a8abc82e703e47b9841082c703e4298816f06c2)))) (q (q (ReplayFast.packedGroup 6 0x3dc5f887e301e705545d540eb809a15447b480d305021e3c3bf80f70c7a2fc43fe80db80da2c5a06bcb2d166a108c59440d3809a0e2c24287450b15031e2b384b9022500360268581076e3da402680c7001a08a4714802f057a0dbc06980d70f0a03ca06bc3b704ce036c1e7883d00ca035a069c04d01b601941db826701a60f3c41e872e81a70134714802f04520dbc15e80c700ca40b4006874906b201342ff8e29005e0edc2c081ed10d203dc2a0801b01a5036e0268e29005e08a41b782bd018e0194816800d07220e2c919834106b22f6a06bc4b3015d01960268e29005e03ac3c78229001a08ac1ac836700ae019406382bd01ee035c29a80f908cd031e02683b70b023da4026800d1c5200bc063800500ca01843c7814b0a5216f2063c04d0e5e013400682291c5200bc1db81cf0012004424f8111025e043c063804d0b0a17fc3008508818f099c3a483cf0d9e031c10a858b0c6619e2069c0d30341003602680db001a08a4714802f08ce162c00a801b051d03e60368cf081b70134714802f076e160406d80890a6a0c2c7b440db809a0edc06d800d045238a401782bd06ce417402c80f386b2035a06dc04d001a036c714802f0b0a03ac019814b0fda1402075c04d076e3d3a06dc04d1c5200bc1db82bd0b02224481f40d381a61abc0bf80db1c963c6c2c482df02ad036e0bf84790256086416f8e4481af06840bf86af048d034e49787bb1c95003602683b70b0200347b440b788ba10fa057cf6f00990036026800d016e3dba006c04d1c5200bc114836f009a0edc2c081ed015e073c13383cf0d9e38a401782b7056a00341a1833d07220ba4063855300be045484640c98bf202d67ec8059136902ce34190b0809b01340a740b188663c9a055c0db13fd024e04980ab03d609ec09a83ba815703b407b80d700d9024e076806b050203da031c63d1ff6073c60286390916024c31185670722000403184ff0882103c21c85db0ad9018e30987fb0ada1ab433f8062814f127c2de4091804214cc0b7814f0b160d8c2c1809080eb184436f402182de00840058611014e1614298899f0b2e0d2c31a86970da605cc35491ed00e9029e010800b090d0086010899f091100860b78021014e14c414087d106961a5c0e280f302c61aa48f68fd8804305bc01080a7a3ca1a3a040c33518c101d67ec843e808f1b04490801f008e1454045836503ae234c47f9161141a07ca023c0470d8224841d580f7003e145448b857b03ae234c48283cd22c20cbc4b288ff023a07cc0f0899f0df20ca448e40478d822484023801f11a5011e28a8f730756245c2bd81d70b0e08148b091790db6022c0a888e3123a03dc1a480a711fe07cc08e81f503c2145c03880470df900862988634803f0084066801b016203dc010806d0da2007c03a800b013e02044b2401f803602c407b802100da1b4405980ab1ee60f240058075003602c407b8021226a1784159852d0552007c161870712fe23b451640b38042006c02680b101ee01b41df815303f21c1c37d870b01660dc436e8a5d15e2032432385c3116a2ba423d869d15c610243a040b380ea26ac03a81f7130902ae03a801b009a02c407b802105521c2c36e859f05521c2c36e87070df601b41b88a43154a191c2e188b508f6194434e8a9b08121d0454e4075803602c407b802100da07c4005822901ce03340448cc080a7145c28e891d0b0a267c2cb88c48043002c03a8021017e02d405880f7003602240388cb4804301d402680b101ee002c00d8581076211ac0298c0501160f7408d91d106920ee44cf8021123901d605880f70016006c1d780f500ea08a402983dd01e20f2405980a480eb27e400580b101ee01d4055913701d501d600d80b101ee002c03880d3114e07c437a80f51ee608c440f807511de232c48040f58016006c044409b8d5e026a069c0b10016006c04480d2816b02c4005801b0112027c06980b481030ebc0f8800b202a3e5c3378080815702ac46140eb81f207dc45f88f90e36239a069c0d301ea002c02680b101ee3efc075801b00e20ebc0f89135070e0f242a283730f2203e4339904902a60d546728ce9085a069207cc1f711d103d61d781f100160f2c0ee866f1f2d03ae1d788c3015623ec17d90150ba62402069c00b07da034c068c81f122d02d6026800b013e3efc4b240b1809a02c4005828112ca02c404f808b004e0d8c1b2800b03e244d41d789f901e20e1c07382911e621b5c4fc800b0d4102c600580b513f21a84026808b06ca02d407881f1001627e40739135070e006c1d787910162009c1b1828101a203ac4538243054e333a078c673043903ae29885370d5e15d43fe863d1bf5034600d85451ac632c433984311ad102ee05d8e5b1ac2223412c91a51b2d02ee12f824504a2361c6af91a51b1d02d6026808b00160a0405f8027196a0134045800b050202fc1b28d7311fa35d41288d7081630134045836300160a0406a80b1236e27e435040b1809a022c1b180d5004e002c14081f1003602c489a83af13f20e1c3c880e71bb608fc6638d610862229c7f28de081630134045836301aa002c14091b6809b002c02640ad9146326a055c8fb11de069c48c407581a223ba014c4910a1e1df2010c51722f9007e03680288017121434780ad090a02ec005815b003e47941e48f7301ee) (q (ReplayFast.packedGroup 6 0x40e104819d0ac2157c01e81070206002c13e820b01ee01fc253841709d63f2c20a8fdb20d221342d280110546128425c8189067229aa105c19d00fe002c105858b1f4e036409f819910b5082e0888115007a041c13e84a100223f6c25342098412002c13e8610841309f40058683007a041c1048415094d082613e807f033a15842af803d020e05ac253419d81820e041c4800b046503062b3800100fd00f613e874322123fa401e87010b36040441f819d024612dc060856700030e0c00040c1839e0e041c980c10e4d067613e8209020e0674083827d2202082467c8ead08523a8a104d109029620e2060c293018103ee13e811501f5081638980f68407126c2a04201800e18620ffc7f3000e1e2a0fdcf2d1a5210ac79241f99aa23d842158f5683bb07740c841f38b5a0f920eecead085e3a5a0eccead09aa3a8a0cec19d086610ac75041b989de0a545154085824e0404430407d8f3247da02ac693124100d66dc8dbd085a36fa015c0350055007600e80770c3d00d60ec811100aa016403c802103721b7a015c1d9004e04440c3808500fa00cc0e0802b006a387470d8e1f0de610b4710403589a600d4743873f1d1500d601a84fd1d1100d674686f3036d00ae013808500fa008401a81dd0f0a1bcc01541dd806a397c03e802103ba1e3411e8e6c83bb009c03e8111055d02160888043010a110c22c81dd1d460764749818709a6044401381d9035207cc750873f04ba385a0f9cf3b1e7a3cfc39f8e1c83bb04440218085022207ca0ecc1270222010c0ec885f218907668838111008610f472f81d90222010c21e80271d1107662028111008610f412b8ea2837314142f881270bed068e016868482c3125c0ee41378642238a07dc043016e3fa481d80fb008602dc7f481610c421a9c09b4161808602dc28f81a30aaa040400581d9037204ec01e912f042e44b209bc043016e03ec28f815b029604dc7f4800b0c420a5404681030e863e947e4844715a2136c3128abc81f7010c05b8fe9001618e40dc858b00160d9409f82f501f6240a09bc043016e055c0d3813703d605844d440a787ea143c74a404d814e0132029c053009900be017804c83eb1a5c02641f38b060132027c04f009907be140804c83db18d402641e7a42601320f0c34b0099077e2a7804c83bb42b402641d7883a01320e6c44f00990726265804c83770c9c02641b78cc201320dac2d50099036606c804c83670fc4026416182c201320d3c6cd009906962cb804c8347453c026419b8e8201320cac8a10099063e22d804c82eb35cc026417388d601320b8c205009905ae72c804c82cf483c0264163965601320adca0d0099055e7c3804c82a7449402641519f7e01320a7c7ad0099052e4cf804c82831b6c026413f85e2013209ad051009904be3cf804c825b080402641278b0a0132091c58f0099046e294804c822b14dc02641138a6a0132088c53100990416297804c820315fc02640a98a76013204ec587009901fe2c9804c80f7164402640758b020132021c02700fe01ec04e80431d1204047454043813a009c03f80a9009a121403a810d008502a6026809d00fe121408280751cf204340544105809a01fc24282ad084e01d40868fe9049e398a04ec6f300fe01ec02687b11f9602747ff4101884e10847438f9b1d1903e60e08027037d03ce30182c5085610c478e40eb8be63f2c18d82b881b701342bf87f881af0ff402640d38d4a2ad2032c04d0aa21564000859280af466c371400187160f7406b804d00ae0194069858b02f2121407980db00020e5441a80ea81af035c58b40db81ae01943a780db03762c5a06dcb17009a14dc31e81b705e607244018bf081af0e2c119804d01f214dc03480d700ae01940698395071612141ee84670186036c14c8c3d0862312206dc46702f202fc06d40f981ee015c03280d3071601b41ee80f3809a162c242846681af015c03280f301a7013429d84570a6a120407b814901a62e2c035838e81a718f459f8b11123e05d2032c04d00ca14ec29784570036120407b858b1ee61abc58b800300d615d2032c04d00020e2c1c880d301f2040424280d7062603dc1ee806482030e2c11940f981a603ce308804d00ae00041ca838b090a19cc14983dd017e05e4233806f0bc22c2206bc04d097e015c00083950d6a0e2c24280f3226a0a4423388a70cf208248fb85370a5203dc7ed806d01ad03ce080804d090a015c1c583dd0cea05e414d846681a700041ca838b072203cc83b8319062206ec07c875107ba0a442c58101097e034c4bd867482031adc31d40f9809a2c3c242904481e701341c5805700020e541ee858b090a229c0bc846701d70a4406dc5e11695034e026805700020e541c59077062206ec3a883dd0522162c242817908ce17845ac8b5d08462d5a02bc04d01a6015c7c380f7009a015c7c380db0e9e119c0368089162d036e1c5801b0465015e02685511ed20e2c2af80d3050203ac0a0812f0a5214d407b805706ae0f74026828101ee019606d846680af034c1c5805707ba119a02bc04d01d614d4069852903420e2c2a88f690abe050414081ed007203cc07c90bd23ae020c0328057071602ac89a86790cde27a415186ca81f30134075853501b503ae02680d3050215440f68f69007215641c5902703fe03ac297863d0342) (ReplayFast.packedGroup 6 0x19c43398917014e3e5406540a78016245c0978021002616340b480370ce219cc0a0815b032a0f4c3c685251f520c8405388de8097012c4518f95009105a60108037221e002c0b481410136012c105416981ce00b42e04131804200dc887820a825f00841068036811f2d6c05f82670c861c8442a4037804200dc01ec839209e064201bc00b0042068436f8021001600f401b8403054a30fc085406f8f421b7a01ec00b00420684205808f016e3fa40378d091a8a094c01e408f8042002c48e812f011e24bc8f28466811f023c0fc412f8042002c48e869d016e3fa4152883707fe04c435585ff025e47ec130842709ae10a40c0412f849a04ba00ec077115a0072075c1270a02425c281406989de238a028c6130f5213e2010c14b003601441ff8599080200147ec801b004201441ff8613022206da028c06900360144088819080d30144088801b0056102436f405182da006c088800b03de03ac0f68169035206bc04586f3036e1724034800b00a205e423389f5019a0dc40ed86c5136503ae088801b0326044400d800b03de19c4339816d1f9643b47f290f701d6229c0f081f5038a47c48f68365052a235c11d416d8222040424b84c700360084093816d104e1b1a0b6c111003605b40b0800b03ce1d3405b416d8222058409e8101092e131c49e801b0042049c20c8fd9037a003c0b6881d0f3a40c440984fa8197102c0658d7908ca3a920aec49502e904c624c867b039104be0e18d08817b203405e812e803307540e781d3040a2ebc00c40f1820204c4442407da3523fd41b2807c816723d43fe8f64811b0ebc1ee8387011a215407880b2811b0ebc1ee83c9070e022c4fc800b06ca03dc0fd808d02ba006c3398089052e0a4c0bd830707c90576859861117da2c3c22081b702fe0572046c17321f6023433980b283f743bc045800b208a044c1b280f713f20ebc1ee83c9228e0e1c22a8673003e175414989f5060e05cc077806d03ba276c85589ca83bb01b413740d38432034c35c8e3881b303640e6415d921a042c3c140d983ba0ebc06c83cb02ba099c56681fb20c246c20fdc26707964654830888683bb0ebc0e680d904ce378c14888771665073600580e680bb017407141b188ce01b4458419d822615020c0c18119d1011e4648047124906066ab90af1a6d044e0058115022606740c481150226002c044811b0302000c13c8303094d060608a8113001602240c4811b0302129c83486bd19f9060608a81130016022408d81a1221e06020cec07100de22e20c4c1150226002c044811b034203dc03888390303102c67a411f81d21ee42d74109923e047a05ac29504ee238a004c0b519f60024752842b1d6d03ce08881152212083a004c0b5001206c2077c8d5008e22f2004ccfb016a002475284291d5d002600481870399002682c85cb00162fac2248009000a07347fc8189113e082408d818120b616b4198814f081a30b2076c07b0246159c10488050b3a0ffa05ac0b501da33ec2188eb681db03cc076910f024e17cc18d8fe317d603bc084807f09ca04fe084800f01820a0c231410980ea229a079c0b50016443c0a590f70be60c6c09a8611122e0fd44fa801f08cd02d605a80f317d63a64064c0c9107103ce64e8c730b960a2a05ac0b51a82180c7f48fcb046d02d674c80f3107202d427884c1031103ce74c8433016a20e40938c9317d622ec11086d2816b20e421980b519262fac064c127104a040424b8567040e100c00380050f6502d607b811502221e8a058c2010cb9023e0478d4b084e355a047c42908663d6a01ec0b103f5002e01e813f001609f4047810d006e2c642018fa501f5023e005827d0c2204fc331808f007a002c8e78272811f04fc19c8215027e002c13e8611043900f613e819d007a042405a808f019202da05ac0f3007a09f405a89bf0f56168c40481068193023c0ee80f2811f032409f808f0b96174407d408f819204fc005827d0806001c04786190c2203ee111821d0449023e01e827d080600140478009106e03cc00581071072082430883e501e6040407d817d013a01fa104c101024612dc06040c9807a0424005827d0c2212f40648fe91ffd032600580c9041103ce005827d0c2203ca105ce79055a39ea079c13f01e6082c10b80c904473eac10e8f32842f082c079827d042e0ffc09f82231f56089c3348d531e9a10947ac422784fa085c1ff820b027e0ce4139422381e639f2105c217044e082a079c27d042e0ffc09f800b01e618843418223044f002c83f40f3827e09f4113822b04e6032433580f28457199409f4227827e087409f82258cd6197c79b42238cd6197c79b8feb1e4610c42118d2f08323caa10ec65b0cd2199479a4217801609f4308800b1f4a082a10ac00b04fa19f2064c03d04fa032209fc00b027d084e6dd84231b7d032e74d80cb1d2502c610984290161084e69384271a55083e1ff84010b3a166c00484a1020502d601e827d0169077601e827d023626fc2534107824e040424b80c08207048c03d8007000a118c04780c0807b09f40818123007a041c09381dd041b443c0c941dd8206048c01e810704fa0642081c03d020e002c13e810300f618440c8c19103ba10c42198e948207002c13e81031ece1844105c00b0cc604fe09f858a841309f4186410384fa040c0cec00b0c21))) (q (q (ReplayFast.packedGroup 6 0xd40258029003615947ee81130b66004425387b3000e0b9a008c01b00160a3433982b90f4a0122006c113001201ec00b80290016005401c80111ff60254144800c802300a40108017002a00e40e7800100f6048c06381e3001609b4399836d0052012c00b80010012073c005807b04da005480c80390042048c063801b0a8220540f18733006a00443cb8385105a1d4c4ad84a6802b0024010801b0a8200a4005807b04da073c0918001002e00d40a9837b076a474431e80e3002a0304063849d007e006433782ba80330aec33885db00ed00560058009002e00840a983b523a2038c1bd8211005100460e7807b0246000400d80211fb205ac2d187b3107e07fa004c07b0002005c025802900360084008800500123f2c02f8789002a15043c781470f1600640b584e508263d9c00e401582962132004c017009600a40058009002a229c7678466802b003c01080150aba0fbc23186190b460074089878e803b073c002801100f6048c00d80210016050c3c5813f0ce900560e780050022003c03d81230002006c010800b018212e406385410f1613b424e8be100ce2db4117807700750026002807b0246000400b80290042002c004801d008a073c06383b50e660db41a88e75002a119a022c1230002005c010800b175e12e443c8466803b0e4c13684b9175d0026007800b00ba048c00b804b0052006c30c8009003a0f3c206401d88c6168c2d5855d1f26008435685090342150426180d30005005e01a804b0052008407b801b008a048c03d8081002e23cc060801d001e0fbc231859b0b46016430784a680b33f2c02f82b8803b01140918081003601ec025802101ee005c47980c106b600a40058fdd003a3f2c1818f8d1f0a0db200ec00b008a048c040801b00f6012c01080f7002e23cc0608fdd00b2007401a8029094e0a3433982b90f36012200bc0810016005c022807b0246007401a804b0052006c91184a7051a19cc4ae8ec901823f7415c8841214601267678049026d020601080450036044c2a0849d1ffa008402580f701020d6a047c49f040502062b08045000200a4040801b0042002c0d880ad08cd0206010852106d901660058017003a00d40258029003640743b884a7051a19cc0474017808a01ec0918001003a012c01080f70016073c05e81e90366003c00b80950ace22cc274817c808b00a40258035008a0164010800b12ba0204071900722a2025c1e782b706660632040c0450052012c01a805912ba006c15c877105ee02da02cc01b0ce2192c3ef80b6808b012c1f2401d809600741f28021003a002c6f18005006a012c01480f70306210c00d8771057219c405b401d8016378c002800700520084091807b00b2007482484e9079e084409280c0803b01640918001003a002c6f18035009600a401080f700360d6c04083cf004203dc47980050ee216bc284836f045a443424e81b3017e15c410d8044810300841b640598042006c0ce401d8016378c003804b0052008400d801d033a01ec091802101ee139c279835b11e6030423183ef0b56168c30e86ad079e0cd415f401d8016378c01a804b0052008407b801b00b200740949049067641ec05b828d057100760058de3000a00d402580290042007419b9048803b006c00580eb0aba13d424e80b7051a19cc00e82b90102184a02cc04b004207ca01bc51701ba119a01ac02100363fa402580f7014a006c0108ff90bfa3e6c0c4814b03e500a602c8037005247d401a402980520ec41ee83c9011600dc00d802101ee00d4005808906d626ec45489f303ba27d202cc00b005a00d401080f7006e006c03680fd0dd61d9c4f991d513a500de0148035078e008407b801b00da01d40668bfd0da2027c01b82cd05ae141c3628a08806f007c1e3802101ee006c03680cd0da2027c5fe80af110207dc14f40358016234c00580d0805300a4005802c8053002c073802101ee006c014803700da2d9c5b28cc101921fb482780590de6001c01a87b302d500de0058037003e03ba01bc0290016039c00d802116ce2d940648db90142357445388351fca00dc2188dbe8143006c5b28b67019236e400589171f9611946e0866f05461b2c47540298052028400580e70042006c6dd80b50816247205acdbb010a330408b84291ff2046c6de40858f42046c04240a18142002c073801b004235746dd8db9106a109466040a18016039c0508029809600a2050c917003636e423282130ce63702025c02101e900de5858b0d003603247ec8fdb1fca332c2d18cd1107e10b40b58cce8053006c01080f700da002c073802d1981008600d80210016004c01b81150096247448b891b07ea117c464857b039624948b880290eb61ae489c404b806e030c025800100f6048c08a802101e621e41f38e771cfa108c73c404b8016008401b81a10c06045428580130096245c464891b124a072c205845f09220fd445287570141012e0058021006e068488780c3081639e201bc00b0042068406580370096002c3398fe922020084887840b0169032e01b804b1f36001c0058ff902b600140718fe90ce6440414a810d0042443c0098965081621ec6b240a788163c92034c29500d1012e098804b0042002c00991e501aa011a025c13102d200dc33886730042002c009812f0b1a012c09780210016004c2c68037221e) (ReplayFast.packedGroup 6 0x400c40258002162a010c00b003605c404d87f1043201ac670401d801646641ab401b800a03da00cc18b13fd005e35782ca802b002c04440138002244c577401185ba028c07f8bca801b1b0c02a8dc4800f0f0c4fd4005800a00840548006800b0014013808a800b17ec00c800d000a432c3864005a3ca001435785fb00320034010800b001e004c00881d102e2058c0b2815f035a08e42588be705da1a0c1cc8016802317ec002903523ca1abc00c90cb000a003400591e50042004400a81be80330014006800b016e0084045836506c61e14531801907960f34001812b0aea0b740704019800a022c010836314c6004c1ee837f075e087c05f863901d2005e07d892102562bbc06a85e11b3900560d0870d000601847c0812b03b2197c2524011801a00140d0810b021e0614030870c801b47940088021001600542e6801707ba00341bf8819228d005e01083cb079a451c073801a802b022c010800b06ca211400683cb079a023407391270345003604580210c2242cc22580050016004c1b283dd00fa0dfc1d78167056e02fc893800d01aa259444640118be2001401082a50c15001600b80210c22005c08880050202005424b84410896015c06b867b031d001600581ef002e008422c801106ca0d8c00c8005166614ac58d801b0c0e031406c901d0ffa259405d80d5196d00662fa905b0e9247b40fa40058042005c008836506c611640888b1b000a00648938de30036416c441401b834642cc15c40198042005c00883650a561164088815910ce42cc00c87fd11ea3c3c79c82451ab100660888867002e0d941b18459163603540704011802e116408881c7003217d4008803f0bb9004600b80190bea116400890d50bb9004600b80190bea008422c8b1b213a03640084019802e008430585cd022211640e2816f0f7e177200bc1110032010c00b802f02a229a40b981a9004e055c8b388831261005e01080910032009c018802b0812044400d81c1009a00cc00b814c803700640188027003a044426981870352009406a801b069900c601584090222049c0808015092e0f140f381a910ad00960888043008d007622687a0803300c400e8363022200940f58173034e00640d584390a090096012801d06ca00c4865836301aa396c67782591cf900c600e836302220d1405b402d8d8226f2012c00b008d00762fd801d022207140b781c7021e002c0078b1b024e0084012807502a20ec4017813317b23fec03181e5079613dc05b802d220e1a02012c10f024e0534020803f016e13dc0128d02803b04440e2816f038e04ec00e40298332370a00ec497024e009406d85dc803301043098406802f46540058019002e007200fc6a51545007601080e902c600b46e140198042066200ac115027a005407c801906ca1c643cc813900f243140788161003e460c00e401f86ca0eb432c801da1ce1de200dce7b1c0639f42938e76803300842c54017a1ce039a00ac021000d0046074802d0332334c6f282491bad00362ba80b280130004003c00b0915000600d802101ee01c40008023000e006c0068009007a006c010800b00120684006800700020274008810100fd004607b851700de33da004c0090002006c0e8800f019200340038021001602240c8400f87060192004c001001a001c0e8801b0042002c0078085001200048bc809d03a2006c0808107033627c42b180508013147c88489650011003e00d86de801b001c000801b001a45e400783f9036d003e000801b21ee43b409a400d8036008407b800b001a068428b910f000e000404e8673014e003c01b8935006214940dc83db00d217b402d884b0bc235ea007c14f032a0f443578003086a15d2003c001013a074400d802100f6001c060800f002207f40898ffc802301ec000809d03a2001c060800d0042006c007808f0002027407b800b0112044c2a08ffd22f20f6c1b68c2d028e0d6a007c49d09321502003c01b002e0044000800b029e04b41c380070ce6012c76780bf012a3d2a003c01b000202740fe92230016003c33a80b10c32129c0038724801f000400d809d03fa488c0ca855d00f60744010800b230e3d9c1f786550206003c2cc8083010d00460058467001b000400d800b02c60f341ee8383001a005400880178132202440586190b36168c3078674802b245c1e683dd07060cbc8b080bf013a074401080f700fe06ec08081b5071e022466d8cb30a3a2254029400d80020f341ee838306fe0274833800b02c605c404580210036003414690f720b645b40728935185a02647cd8193002300040b881d10036008403d84ed0339003600083cd07ba0e0c1bf832f001645840b1817100360084006922300220224253401180020f341ee838302c605c40e8801b01da02c44058674801b02fc04e81d101ee01fc0dd854d020206d4006800908fa14741ec8d28801b24d40ef81770dbd002665f8cbd1612109c2168cbb019232e2000c02900020f2c00f8229004203dc00d800b13f21c7c05f849502ba03bc1bf806d057622dc65a40018002002401a804b0036064a004c001006a012c014801b0322006c7e582348003044c008800b00420034004807b0246000400b8035009600a400d85410b6620540a38de3007e0054253828d0ce6012200ac01b1f963f943864011801600840068009002e)) (q (ReplayFast.packedGroup 5 0x140078163018a05c40e8801308be00042698003006600a41d5804101be0034022832d005500160098005000628044bb80490756001a002c0370002009400d81190e161b7400287c5002500160018053000a0eac3208032800b000c01280530002006c08c87070df600e400940038046000c00e80190007000c2858001004a006c0aa811923220052000c00b004a000403a80088003004401980290756000402783c7007e004a000c011006600a41d58005009a058c007814b018a00c445a86ff0ec2004c0008007008200f40178621008a00ac8ca8a1506023dc2008c011003a008413880130c52005a010c011009e458444d401da39a013a008c011008e008400e86c1137a0f1c013401d80a21d141dc8054802307c4008829d039a010c0108db4802327e44844009803a041400440078072451402540018002001c0084027804e004202acbfd0021014e00083de80a3024c008404f800202aa026c00112d5012e1f480108093000447840478002240a022c0010331010e06780108017002c0d0400380060692020c5e5002100fe6428010807b2e04008403b8016000c61140398fd2004201bc0cd002100d6051801080670004582403180022bda017c001151900ae0008a3a805300044dc402185ba004200fc00101d10076001807e802f00040058639017e25946bf40158022024c0cf8172802300040058072801b000420d4007800e26f400882ef000e042431e80050292383c4b386c305de04240064011800e2be2006c06b0021001e177863d000a0524003800d023a005400b8013014635bc0058ca912b1005e17782550d8500562be8b510dfe1d841f48012801b26c4003c68b02420bbc31e80051065000e0058127034200040058073024e0274091801d00061fc435780170216001c20487e1003d000e005801d0246009400d8005013a0f247b98003200e378c89981970e8a0512001c01d001a00ac0108029001600947b98123000a27e40018015233240f402781512341000e01283c90246006c48686bd00060cd41254021803a048c09387b90216075c08f401d801600340158123004a0014093809d0aaa16b40bf877b06663dcc00e80db00520ae47d290030e1900360158025000a049c04e800d0b5a05fc1988f73204e00740b980208053027407485ef005100860058025000a049c04e877b1d9e0f741d780b8801b048c0938025003600140068197004200141e48f7307ba0ec40a4400d801600ac0918025000a049c04e8b0f005e042c35787b9066a0f247b986631ef20aac142800c805f049c221904e8057022c0124017804a0014093809d002d009e16c87868033) (ReplayFast.packedGroup 1 0x3000200b40008025000a0f3400980351156226c4fc8045003e00ec6c04001804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25354 : (runProg 6 (evenMask 217) (s25354,get4 s25354 0) p25354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h60 h63 h64 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25354 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z774 u80 80),(R (R (R Z5310 u60 60) u124 124) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1760 u102 102),Z6362,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2617 113),Z7181,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4595 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1118,(R (R Z5623 u102 102) u126 126),Z1118,Z1118⟩,⟨(R u104 Z2074 104),Z6580,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2934 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z380,(R Z4840 u102 102),Z380,Z380⟩,⟨Z1335,(R (R Z5863 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2237,(R (R Z6791 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩,⟨⟨Z562,Z5103,Z562,Z562⟩,⟨(R u93 Z1487 93),Z6154,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),(R (R Z5470 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,Z6416,Z1820,Z1820⟩,⟨Z2734,Z7242,Z2734,Z2734⟩⟩,⟨⟨Z261,(R (R Z4700 u60 60) u124 124),Z261,Z261⟩,⟨Z1155,(R Z5676 u102 102),Z1155,Z1155⟩,⟨Z2133,Z6660,Z2133,Z2133⟩,⟨(R u63 Z3012 63),(R (R Z7454 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z475,(R (R Z4898 u60 60) u124 124),Z475,Z475⟩,⟨Z1370,(R Z5984 u88 88),Z1370,Z1370⟩,⟨(R Z2263 u60 60),Z6815,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3536,(R Z7646 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5154 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1505 29),Z6210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6994,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4333 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),(R (R Z5518 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u104 Z1850 104),(R Z6460 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7314,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4755,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1202 20),Z5733,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2177,(R (R Z6733 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (R Z7481 u16 16) u80 80),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨Z503,Z4969,Z503,Z503⟩,⟨Z1409,Z6022,Z1409,Z1409⟩,⟨(R Z2292 u124 124),Z6843,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3632,Z7703,Z3632,Z3632⟩⟩,⟨⟨(R Z614 u80 80),(R Z5213 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6270,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4519 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),(R (R Z5569 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1917 109),Z6518,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2847,(R (R Z7404 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z347,Z4809,Z347,Z347⟩,⟨Z1225,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1225,Z1225⟩,⟨(R Z2211 u47 47),(R (R Z6764 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩,⟨⟨Z541,Z5037,Z541,Z541⟩,⟨Z1442,Z6090,Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R Z6889 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3675,Z7821,Z3675,Z3675⟩⟩,⟨⟨Z696,(R (R Z5255 u60 60) u124 124),Z696,Z696⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6314 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2577 49),(R Z7112 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4115 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5429 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6380,Z1765,Z1765⟩,⟨(R Z2675 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4615 u102 102) u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R (R Z5640 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),Z6592,(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,⟨Z2964,(R (R Z7435 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4854,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,Z5956,Z1348,Z1348⟩,⟨Z2241,Z6797,Z2241,Z2241⟩,⟨Z3463,Z7614,Z3463,Z3463⟩⟩,⟨⟨Z567,(R Z5118 u102 102),Z567,Z567⟩,⟨(R u93 Z1491 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6947 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4207,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R Z5477 u102 102),Z962,Z962⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,⟨Z2750,Z7287,Z2750,Z2750⟩⟩,⟨⟨Z270,(R (R (R Z4722 u60 60) u124 124) u126 126),Z270,Z270⟩,⟨Z1172,(R Z5691 u126 126),Z1172,Z1172⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,⟨Z3045,(R (R Z7458 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z488,Z4910,Z488,Z488⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨Z2269,(R Z6822 u88 88),Z2269,Z2269⟩,⟨Z3564,(R Z7655 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z593,(R Z5161 u102 102),Z593,Z593⟩,⟨(R u29 Z1509 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z7016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4358 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z997 20),(R (R Z5529 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u104 Z1855 104),(R Z6472 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2817,Z7346,Z2817,Z2817⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4765 u60 60) u124 124),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u20 Z1207 20),Z5739,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2184,Z6737,Z2184,Z2184⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7490,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z508,Z4986,Z508,Z508⟩,⟨Z1413,(R (R Z6042 u16 16) u80 80),Z1413,Z1413⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6852,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3639,Z7735,Z3639,Z3639⟩⟩,⟨⟨Z618,Z5225,Z618,Z618⟩,⟨(R u93 Z1580 93),Z6284,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z7082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4542 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z5579 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),Z6536,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u64 Z2855 64),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4814,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z6773,Z2219,Z2219⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩,⟨⟨Z545,(R (R Z5048 u60 60) u124 124),Z545,Z545⟩,⟨(R (R Z1461 u84 84) u124 124),Z6118,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,Z6895,Z2329,Z2329⟩,Z3682⟩,⟨⟨(R Z719 u80 80),(R (R Z5265 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z7130,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5438,Z883,Z883⟩,⟨Z1800,Z6394,Z1800,Z1800⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7200 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4664 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5650 u60 60) u124 124) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z6632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7442 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4865 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5964,Z1354,Z1354⟩,⟨Z2246,Z6803,Z2246,Z2246⟩,⟨Z3495,Z7630,Z3495,Z3495⟩⟩,⟨⟨Z574,(R Z5129 u102 102),Z574,Z574⟩,⟨(R u93 Z1495 93),Z6182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2472 104),(R Z6959 u88 88),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4242 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u84 84),Z5494,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1834,Z6438,Z1834,Z1834⟩,⟨Z2764,(R (R Z7300 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z284,Z4736,Z284,Z284⟩,⟨Z1192,(R Z5700 u126 126),Z1192,Z1192⟩,⟨Z2157,Z6713,Z2157,Z2157⟩,⟨(R Z3049 u124 124),(R (R Z7470 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z495,Z4922,Z495,Z495⟩,⟨Z1392,Z6004,Z1392,Z1392⟩,⟨Z2275,(R Z6826 u88 88),Z2275,Z2275⟩,⟨Z3575,(R Z7669 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z600,(R (R Z5175 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1529 93),Z6244,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z7066,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4431,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),Z5538,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1859,(R Z6480 u88 88),Z1859,Z1859⟩,⟨(R (R Z2837 u103 103) u127 127),Z7381,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4775 u102 102),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1212 20),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2188,Z6742,Z2188,Z2188⟩,⟨Z3319,Z7496,Z3319,Z3319⟩⟩,⟨⟨Z512,(R (R Z4999 u60 60) u124 124),Z512,Z512⟩,⟨(R u20 Z1418 20),(R Z6054 u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2316 109),Z6867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3647,Z7763,Z3647,Z3647⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5231,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z7095 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4548 u126 126),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1095,Z5601,Z1095,Z1095⟩,⟨(R u39 Z1996 39),Z6548,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u104 Z2872 104),(R (R Z7419 u16 16) u80 80),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z356,Z4819,Z356,Z356⟩,⟨Z1316,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z1316,Z1316⟩,⟨Z2224,(R (R Z6782 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3399,Z7554,Z3399,Z3399⟩⟩,⟨⟨Z550,Z5062,Z550,Z550⟩,⟨(R u29 Z1468 29),Z6126,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3707⟩,⟨⟨Z724,(R Z5281 u102 102),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7152,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4040 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4175,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R Z5455 u102 102),Z927,Z927⟩,⟨(R Z1814 u103 103),Z6408,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R Z7235 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4684 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,(R (R Z5660 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 Z2115 109),Z6648,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R (R Z7448 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4874 u102 102) u126 126),Z455,Z455⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨Z2253,Z6809,Z2253,Z2253⟩,⟨Z3528,(R Z7638 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z581,Z5144,Z581,Z581⟩,⟨(R u93 Z1499 93),Z6196,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R Z6977 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4248 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z988,(R Z5501 u126 126),Z988,Z988⟩,⟨(R u104 Z1845 104),(R Z6452 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7304 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z294,(R (R Z4748 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1197 u88 88),(R Z5718 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,Z6721,Z2166,Z2166⟩,⟨(R u64 Z3169 64),(R (R Z7475 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z499,Z4952,Z499,Z499⟩,⟨Z1402,Z6012,Z1402,Z1402⟩,⟨Z2283,Z6834,Z2283,Z2283⟩,⟨Z3595,(R Z7682 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z607,(R (R Z5187 u60 60) u124 124),Z607,Z607⟩,⟨Z1553,Z6256,Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4475,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),(R (R Z5548 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u104 Z1863 104),Z6496,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2841,(R (R Z7398 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z332,Z4800,Z332,Z332⟩,⟨Z1217,(R (R Z5771 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2199,Z6753,Z2199,Z2199⟩,⟨Z3327,(R Z7505 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z524,Z5014,Z524,Z524⟩,⟨Z1425,Z6068,Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z6878,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3656,Z7782,Z3656,Z3656⟩⟩,⟨⟨(R Z692 u16 16),Z5247,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7107 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3983⟩⟩,⟨⟨⟨Z176,Z4576,Z176,Z176⟩,⟨Z1111,(R (R Z5614 u60 60) u124 124),Z1111,Z1111⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6564,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u49 Z2895 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4824 u126 126),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1327,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1327,Z1327⟩,⟨Z2231,(R (R Z6787 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3451,(R Z7571 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z557,Z5088,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),Z6142,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2337 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3718⟩,⟨⟨(R Z750 u47 47),Z5299,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1735,(R Z6354 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z7168,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4107,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,Z5420,Z776,Z776⟩,⟨(R Z1761 u102 102),Z6366,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z189,(R Z4607 u102 102),Z189,Z189⟩,⟨Z1119,Z5633,Z1119,Z1119⟩,⟨(R u104 Z2075 104),Z6584,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2939 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4842,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1336,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1336,Z1336⟩,⟨Z2238,Z6793,Z2238,Z2238⟩,⟨Z3458,Z7585,Z3458,Z3458⟩⟩,⟨⟨Z563,(R Z5106 u102 102),Z563,Z563⟩,⟨(R u93 Z1488 93),Z6156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3729⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨(R Z933 u84 84),(R Z5474 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,Z6422,Z1821,Z1821⟩,⟨Z2742,Z7275,Z2742,Z2742⟩⟩,⟨⟨Z262,(R (R Z4711 u60 60) u124 124),Z262,Z262⟩,⟨Z1158,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1158,Z1158⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨(R u63 Z3017 63),(R (R Z7455 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z478,(R Z4899 u126 126),Z478,Z478⟩,⟨Z1380,Z5986,Z1380,Z1380⟩,⟨Z2264,(R Z6818 u88 88),Z2264,Z2264⟩,⟨Z3540,(R Z7648 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z589,(R Z5158 u102 102),Z589,Z589⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z6995,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4334 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z994 20),(R Z5523 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 Z1851 104),(R Z6466 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u39 Z2797 39),(R Z7320 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4759 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1204,Z5734,Z1204,Z1204⟩,⟨Z2178,Z6734,Z2178,Z2178⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z7484 u16 16) u80 80),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z504,(R (R Z4976 u60 60) u124 124),Z504,Z504⟩,⟨Z1410,Z6024,Z1410,Z1410⟩,⟨(R Z2294 u124 124),Z6849,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3633,Z7716,Z3633,Z3633⟩⟩,⟨⟨Z615,Z5217,Z615,Z615⟩,⟨(R u29 Z1567 29),Z6272,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4520 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5573,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6524,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u64 Z2849 64),(R (R Z7405 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4810 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2215 u47 47),Z6768,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3352,Z7517,Z3352,Z3352⟩⟩,⟨⟨Z542,(R (R Z5039 u60 60) u124 124),Z542,Z542⟩,⟨Z1445,Z6106,Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6891,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3677,Z7830,Z3677,Z3677⟩⟩,⟨⟨Z714,(R Z5256 u126 126),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z7122,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),Z6382,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7196 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4616 u102 102) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1138,(R (R Z5644 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),Z6594,(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,⟨Z2965,(R (R Z7437 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R Z4856 u60 60) u124 124),Z406,Z406⟩,⟨Z1349,Z5958,Z1349,Z1349⟩,⟨Z2242,Z6799,Z2242,Z2242⟩,⟨Z3464,Z7618,Z3464,Z3464⟩⟩,⟨⟨Z568,Z5122,Z568,Z568⟩,⟨(R u93 Z1492 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6950,Z2435,Z2435⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R (R (R Z5478 u60 60) u102 102) u124 124),Z979,Z979⟩,⟨Z1828,Z6430,Z1828,Z1828⟩,⟨Z2751,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z275,(R (R (R Z4723 u60 60) u124 124) u126 126),Z275,Z275⟩,⟨Z1173,Z5693,Z1173,Z1173⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z489,Z4916,Z489,Z489⟩,⟨Z1388,Z5994,Z1388,Z1388⟩,⟨Z2270,(R Z6823 u88 88),Z2270,Z2270⟩,⟨Z3566,(R Z7656 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z594,(R (R (R Z5162 u60 60) u102 102) u124 124),Z594,Z594⟩,⟨(R u29 Z1510 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z7017,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4359 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z998 20),(R Z5533 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u104 Z1856 104),(R Z6474 u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2820,Z7351,Z2820,Z2820⟩⟩,⟨⟨Z308,Z4769,Z308,Z308⟩,⟨(R u20 Z1208 20),(R (R Z5740 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2185,Z6738,Z2185,Z2185⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7492,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z509,(R (R Z4988 u60 60) u124 124),Z509,Z509⟩,⟨Z1414,(R (R Z6044 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6854,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5226 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z6286,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R Z7083 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4543 u60 60) u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1077 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u40 40),Z6542,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u64 Z2858 64),(R (R Z7412 u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4815,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,(R (R Z6779 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3392,Z7547,Z3392,Z3392⟩⟩,⟨⟨Z546,(R (R Z5051 u60 60) u124 124),Z546,Z546⟩,⟨(R (R Z1463 u84 84) u124 124),Z6120,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3684⟩,⟨⟨(R Z720 u80 80),(R Z5266 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z7131,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z894 20),Z5439,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1811,(R Z6402 u88 88),Z1811,Z1811⟩,⟨(R (R Z2680 u84 84) u124 124),Z7224,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4667 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5653,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2096 45),Z6636,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7444 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4871 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5968,Z1355,Z1355⟩,⟨Z2247,(R Z6806 u88 88),Z2247,Z2247⟩,⟨Z3498,(R Z7633 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z575,Z5133,Z575,Z575⟩,⟨(R u93 Z1496 93),(R Z6186 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6973 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4243 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u84 84),(R (R Z5496 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,⟨Z2773,(R (R Z7301 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z285,Z4737,Z285,Z285⟩,⟨Z1193,(R (R Z5702 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2158,Z6714,Z2158,Z2158⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z496,Z4932,Z496,Z496⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨Z2277,Z6830,Z2277,Z2277⟩,⟨Z3589,(R Z7673 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z601,(R Z5176 u126 126),Z601,Z601⟩,⟨(R u93 Z1531 93),(R Z6246 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4443,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),(R (R Z5539 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1860,(R Z6484 u88 88),Z1860,Z1860⟩,⟨(R (R Z2838 u103 103) u127 127),Z7386,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z328,(R (R Z4781 u60 60) u124 124),Z328,Z328⟩,⟨(R u20 Z1213 20),(R Z5757 u102 102),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2189,Z6744,Z2189,Z2189⟩,⟨Z3320,Z7498,Z3320,Z3320⟩⟩,⟨⟨Z518,(R Z5000 u126 126),Z518,Z518⟩,⟨Z1419,Z6058,Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z6869,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3649,Z7776,Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5232 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z7100,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3885⟩⟩,⟨⟨⟨Z163,(R Z4555 u102 102),Z163,Z163⟩,⟨Z1096,Z5603,Z1096,Z1096⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6552,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u104 Z2878 104),(R (R Z7421 u16 16) u80 80),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z359,Z4821,Z359,Z359⟩,⟨Z1321,(R (R Z5840 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2225,(R (R Z6783 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3417,Z7564,Z3417,Z3417⟩⟩,⟨⟨Z551,(R Z5064 u102 102),Z551,Z551⟩,⟨(R u29 Z1470 29),Z6130,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3710⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (R Z5282 u60 60) u102 102) u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1712,(R (R Z6342 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7154,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4043 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4179 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z929,(R (R Z5461 u60 60) u124 124),Z929,Z929⟩,⟨Z1815,Z6410,Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7238,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4697 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),(R Z5673 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6654,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7449 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4886 u60 60) u124 124),Z459,Z459⟩,⟨Z1359,Z5978,Z1359,Z1359⟩,⟨Z2255,Z6811,Z2255,Z2255⟩,⟨Z3531,(R Z7641 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z585,(R (R Z5145 u60 60) u124 124),Z585,Z585⟩,⟨Z1500,Z6200,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z6979 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),(R (R Z5503 u60 60) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1847,(R Z6454 u88 88),Z1847,Z1847⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4749 u126 126),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1198 u88 88),(R Z5720 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2171,Z6722,Z2171,Z2171⟩,⟨(R Z3183 u61 61),(R (R Z7476 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z500,Z4961,Z500,Z500⟩,⟨Z1406,Z6014,Z1406,Z1406⟩,⟨Z2286,Z6839,Z2286,Z2286⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩,⟨⟨Z611,(R Z5188 u126 126),Z611,Z611⟩,⟨(R u29 Z1556 29),Z6258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4502 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),(R Z5555 u102 102),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1864,Z6500,Z1864,Z1864⟩,⟨(R u64 Z2842 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z334,Z4802,Z334,Z334⟩,⟨(R u20 Z1218 20),(R (R Z5780 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2205,Z6757,Z2205,Z2205⟩,⟨Z3333,(R Z7506 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z531,(R (R Z5018 u60 60) u124 124),Z531,Z531⟩,⟨(R u20 Z1427 20),Z6078,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2321 109),Z6881,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3671,Z7785,Z3671,Z3671⟩⟩,⟨⟨(R Z693 u16 16),(R Z5249 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6308 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2574,(R Z7108 u88 88),Z2574,Z2574⟩,Z3984⟩⟩,⟨⟨⟨Z178,(R (R Z4579 u60 60) u124 124),Z178,Z178⟩,⟨Z1114,(R Z5620 u102 102),Z1114,Z1114⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),Z6574,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u113 Z2921 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4829 u102 102),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1328,(R (R Z5854 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2232,(R (R Z6788 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3452,(R Z7572 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z559,(R Z5093 u102 102),Z559,Z559⟩,⟨(R u93 Z1484 93),Z6146,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3719⟩,⟨⟨(R Z771 u80 80),(R (R Z5300 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,(R Z6356 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z7170,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4110 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z6374,Z1762,Z1762⟩,⟨(R u20 Z2647 20),(R (R Z7191 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1120,(R (R Z5635 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u104 Z2076 104),Z6586,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2942,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4846 u60 60) u124 124),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1344,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1344,Z1344⟩,⟨Z2239,(R Z6794 u88 88),Z2239,Z2239⟩,⟨Z3460,Z7599,Z3460,Z3460⟩⟩,⟨⟨Z564,(R (R Z5112 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1489 93),Z6162,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4198,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R Z5475 u102 102),Z936,Z936⟩,⟨Z1822,Z6424,Z1822,Z1822⟩,⟨Z2748,Z7280,Z2748,Z2748⟩⟩,⟨⟨Z263,(R (R Z4712 u60 60) u124 124),Z263,Z263⟩,⟨Z1167,(R (R Z5678 u102 102) u126 126),Z1167,Z1167⟩,⟨Z2145,Z6668,Z2145,Z2145⟩,⟨(R u63 Z3018 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z483,(R (R (R Z4901 u60 60) u124 124) u126 126),Z483,Z483⟩,⟨Z1381,Z5988,Z1381,Z1381⟩,⟨(R Z2266 u60 60),(R Z6819 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3543,(R Z7653 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R Z590 u16 16),(R Z5159 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1507 29),Z6222,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z7002,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩⟩,⟨⟨⟨Z87,(R Z4336 u102 102),Z87,Z87⟩,⟨(R u20 Z995 20),Z5526,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1852,(R Z6468 u88 88),Z1852,Z1852⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7332 u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z300,Z4761,Z300,Z300⟩,⟨Z1205,(R (R Z5735 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R u64 (R u63 Z3268 63) 64),(R (R Z7486 u16 16) u80 80),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z506,(R Z4977 u126 126),Z506,Z506⟩,⟨Z1411,Z6030,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6850,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3635,Z7730,Z3635,Z3635⟩⟩,⟨⟨(R Z616 u80 80),Z5223,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6278,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4537,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,⟨(R u64 Z2851 64),(R (R Z7406 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4811 u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5800 u102 102) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,Z6769,Z2217,Z2217⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨Z543,Z5042,Z543,Z543⟩,⟨Z1451,(R (R Z6110 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2326 109),Z6892,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3679,Z7849,Z3679,Z3679⟩⟩,⟨⟨Z715,Z5263,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6322 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z7124,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5436,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨(R Z2677 u84 84),(R (R Z7197 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4662 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R Z5647 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),Z6596,(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,⟨(R Z2967 u60 60),(R (R Z7438 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4857 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z5960,Z1351,Z1351⟩,⟨Z2243,Z6800,Z2243,Z2243⟩,⟨Z3465,Z7620,Z3465,Z3465⟩⟩,⟨⟨Z569,(R (R Z5124 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1493 93),Z6178,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6952,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4219 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R (R Z5479 u102 102) u126 126),Z980,Z980⟩,⟨Z1832,Z6434,Z1832,Z1832⟩,⟨Z2754,(R (R Z7296 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z276,(R (R (R Z4724 u60 60) u124 124) u126 126),Z276,Z276⟩,⟨Z1187,Z5694,Z1187,Z1187⟩,⟨Z2152,Z6680,Z2152,Z2152⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4918 u60 60) u124 124),Z491,Z491⟩,⟨Z1389,Z5996,Z1389,Z1389⟩,⟨Z2272,(R Z6824 u88 88),Z2272,Z2272⟩,⟨Z3569,(R Z7667 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z595,(R (R Z5163 u102 102) u126 126),Z595,Z595⟩,⟨(R u93 Z1527 93),Z6238,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z7022,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4360 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z999 20),Z5535,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u104 Z1857 104),(R Z6476 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7364,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z309 39),Z4772,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,(R (R Z5744 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2186,Z6739,Z2186,Z2186⟩,⟨(R u64 Z3279 64),Z7494,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z510,(R Z4989 u126 126),Z510,Z510⟩,⟨(R u20 Z1415 20),Z6046,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2314 109),Z6863,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3642,Z7754,Z3642,Z3642⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5229,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6288,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z7084,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3881⟩⟩,⟨⟨⟨Z159,(R (R Z4544 u60 60) u124 124),Z159,Z159⟩,⟨(R u93 Z1082 93),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),Z6544,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2867,(R (R Z7414 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z353,Z4816,Z353,Z353⟩,⟨Z1304,(R (R Z5809 u102 102) u126 126),Z1304,Z1304⟩,⟨Z2222,(R (R Z6780 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3393,Z7549,Z3393,Z3393⟩⟩,⟨⟨Z547,(R (R (R Z5054 u60 60) u124 124) u126 126),Z547,Z547⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6905 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3688⟩,⟨⟨(R Z721 u80 80),Z5273,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4038 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4155 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5441 u126 126),Z908,Z908⟩,⟨(R Z1812 u103 103),(R Z6404 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7227 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4668 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5658,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2107,Z6640,Z2107,Z2107⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4872 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5970 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2249,Z6807,Z2249,Z2249⟩,⟨Z3506,(R Z7636 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z579,(R Z5139 u102 102),Z579,Z579⟩,⟨(R u93 Z1497 93),(R Z6188 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),(R Z6975 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4244 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u84 84),(R Z5497 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1839 u40 40),Z6444,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7302 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z287,Z4738,Z287,Z287⟩,⟨(R Z1195 u88 88),(R (R (R Z5705 u60 60) u124 124) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,(R (R Z6716 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z497,(R (R Z4934 u60 60) u124 124),Z497,Z497⟩,⟨Z1395,Z6008,Z1395,Z1395⟩,⟨Z2279,Z6832,Z2279,Z2279⟩,⟨Z3591,(R Z7674 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z605,(R (R Z5180 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1532 93),(R Z6248 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4458 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),(R Z5540 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u104 Z1861 104),(R Z6488 u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7393,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z329,(R Z4782 u126 126),Z329,Z329⟩,⟨(R u20 Z1214 20),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2197,Z6748,Z2197,Z2197⟩,⟨Z3323,(R Z7501 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z519,Z5005,Z519,Z519⟩,⟨(R u20 Z1421 20),Z6062,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2318 109),Z6871,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3652,Z7777,Z3652,Z3652⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5242,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z7101,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3975⟩⟩,⟨⟨⟨Z172,(R Z4556 u102 102),Z172,Z172⟩,⟨Z1107,(R (R Z5605 u60 60) u124 124),Z1107,Z1107⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6556,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z365,Z4822,Z365,Z365⟩,⟨Z1322,(R (R Z5844 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2229,(R (R Z6784 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3430,(R Z7567 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z555,Z5068,Z555,Z555⟩,⟨(R u29 Z1477 29),Z6134,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3712⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5295 u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1723,(R (R Z6344 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z7159,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4044 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4183 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),(R Z5462 u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),Z6412,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2726 113),Z7239,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,(R (R Z4698 u60 60) u124 124),Z244,Z244⟩,⟨Z1148,(R Z5674 u102 102),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z7450 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z471,(R (R Z4891 u60 60) u124 124),Z471,Z471⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨Z2257,Z6812,Z2257,Z2257⟩,⟨Z3533,(R Z7643 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R Z586 u16 16),(R Z5146 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),Z6206,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z6980 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1848,(R Z6456 u88 88),Z1848,Z1848⟩,⟨(R (R Z2786 u102 102) u126 126),Z7307,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4751,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1199 u88 88),(R (R (R Z5722 u60 60) u102 102) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,Z6724,Z2175,Z2175⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z7477 u16 16) u80 80),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z501,(R (R Z4963 u60 60) u124 124),Z501,Z501⟩,⟨Z1407,Z6016,Z1407,Z1407⟩,⟨Z2290,Z6841,Z2290,Z2290⟩,⟨Z3614,Z7698,Z3614,Z3614⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),Z6260,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4504 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1868,Z6508,Z1868,Z1868⟩,⟨Z2844,(R (R Z7400 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z340,(R Z4804 u102 102),Z340,Z340⟩,⟨(R u20 Z1220 20),(R (R Z5783 u60 60) u124 124),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2209,Z6758,Z2209,Z2209⟩,⟨Z3335,(R Z7507 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z536,(R (R (R Z5026 u60 60) u102 102) u124 124),Z536,Z536⟩,⟨(R u20 Z1430 20),Z6080,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2322 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3672,Z7794,Z3672,Z3672⟩⟩,⟨⟨(R Z694 u16 16),Z5253,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6310 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2575,(R Z7109 u88 88),Z2575,Z2575⟩,Z3991⟩⟩,⟨⟨⟨Z182,(R (R Z4580 u60 60) u124 124),Z182,Z182⟩,⟨Z1116,(R Z5621 u102 102),Z1116,Z1116⟩,⟨(R (R u39 Z2003 39) u47 47),Z6576,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2927 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4831,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1329,(R (R Z5857 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2235,(R (R Z6789 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3454,(R Z7575 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z560,Z5096,Z560,Z560⟩,⟨(R u93 Z1485 93),Z6148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3724⟩,⟨⟨(R Z772 u80 80),(R (R Z5304 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1737,Z6358,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4111 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u102 102),Z6378,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2649 u60 60),(R (R Z7192 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1121,(R Z5636 u126 126),Z1121,Z1121⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),Z6588,(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,⟨Z2946,(R (R Z7434 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z392 104),Z4852,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1347,Z5954,Z1347,Z1347⟩,⟨Z2240,Z6795,Z2240,Z2240⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩,⟨⟨Z565,Z5116,Z565,Z565⟩,⟨(R u93 Z1490 93),Z6164,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6946,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4203,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z941 20),(R Z5476 u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1826,Z6426,Z1826,Z1826⟩,⟨Z2749,Z7283,Z2749,Z2749⟩⟩,⟨⟨Z267,(R Z4716 u126 126),Z267,Z267⟩,⟨Z1169,(R (R Z5690 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2146,Z6673,Z2146,Z2146⟩,⟨(R Z3023 u60 60),(R (R Z7457 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z486,Z4906,Z486,Z486⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨(R Z2268 u60 60),(R Z6820 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3551,(R Z7654 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R Z591 u16 16),(R Z5160 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1508 29),Z6224,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z7004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3810⟩⟩,⟨⟨⟨Z88,Z4356,Z88,Z88⟩,⟨(R u20 Z996 20),Z5527,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1854,(R Z6470 u88 88),Z1854,Z1854⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7344,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u39 Z304 39),Z4763,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u20 Z1206 20),(R Z5736 u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2183,(R Z6736 u88 88),Z2183,Z2183⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z7489 u88 88),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z507,Z4980,Z507,Z507⟩,⟨Z1412,Z6034,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6851,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3637,Z7734,Z3637,Z3637⟩⟩,⟨⟨(R Z617 u80 80),Z5224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6280,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2549 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3877⟩⟩,⟨⟨⟨Z139,Z4539,Z139,Z139⟩,⟨(R u93 Z1070 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),Z6534,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2853,(R (R Z7409 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z350 u103 103),Z4813,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5803 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,Z6772,Z2218,Z2218⟩,⟨Z3375,Z7534,Z3375,Z3375⟩⟩,⟨⟨Z544,(R (R Z5044 u60 60) u124 124),Z544,Z544⟩,⟨(R Z1460 u84 84),(R (R Z6112 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),Z6894,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3680⟩,⟨⟨(R Z718 u80 80),Z5264,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z7128,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5437,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z6392,Z1799,Z1799⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7199 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4663 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1140,(R Z5648 u126 126),Z1140,Z1140⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R (R Z7439 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5962,Z1353,Z1353⟩,⟨Z2244,Z6801,Z2244,Z2244⟩,⟨Z3467,Z7627,Z3467,Z3467⟩⟩,⟨⟨Z573,(R Z5125 u126 126),Z573,Z573⟩,⟨(R u93 Z1494 93),Z6180,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2466 104),Z6953,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4239,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,(R (R Z5491 u60 60) u124 124),Z981,Z981⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨Z2757,(R (R Z7298 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z281,Z4733,Z281,Z281⟩,⟨Z1191,(R (R Z5699 u60 60) u124 124),Z1191,Z1191⟩,⟨Z2156,Z6704,Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z492,(R Z4919 u126 126),Z492,Z492⟩,⟨Z1391,Z6002,Z1391,Z1391⟩,⟨Z2273,(R Z6825 u88 88),Z2273,Z2273⟩,⟨Z3572,(R Z7668 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z599,Z5173,Z599,Z599⟩,⟨(R u93 Z1528 93),Z6242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z7056 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4410 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z5537,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1858,(R Z6478 u88 88),Z1858,Z1858⟩,⟨(R Z2836 u103 103),Z7377,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u39 Z310 39),Z4773,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1210,(R (R Z5747 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2187,Z6741,Z2187,Z2187⟩,⟨Z3318,Z7495,Z3318,Z3318⟩⟩,⟨⟨Z511,Z4997,Z511,Z511⟩,⟨Z1416,Z6050,Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6864,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3644,Z7759,Z3644,Z3644⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5230,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z7089,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4547 u126 126),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1083 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u40 40),Z6546,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2869 104),(R (R Z7417 u16 16) u80 80),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z354,(R Z4817 u102 102),Z354,Z354⟩,⟨Z1307,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1307,Z1307⟩,⟨Z2223,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨Z3395,Z7552,Z3395,Z3395⟩⟩,⟨⟨Z548,Z5058,Z548,Z548⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6124 u88 88),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z6914,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3704⟩,⟨⟨Z722,(R (R Z5274 u60 60) u124 124),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z7139,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z5449,Z926,Z926⟩,⟨(R Z1813 u103 103),Z6406,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7229 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4683 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5659,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6644,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2996 u124 124),(R (R Z7447 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5972 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2251,Z6808,Z2251,Z2251⟩,⟨Z3527,(R Z7637 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z580,Z5141,Z580,Z580⟩,⟨(R u93 Z1498 93),Z6192,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z6976 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4247 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u84 84),(R (R Z5500 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1840 u40 40),(R Z6450 u88 88),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2783 u102 102),(R (R Z7303 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z290,Z4744,Z290,Z290⟩,⟨(R Z1196 u88 88),(R (R Z5714 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,(R Z6719 u88 88),Z2164,Z2164⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7474 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z498,(R Z4935 u126 126),Z498,Z498⟩,⟨Z1396,Z6010,Z1396,Z1396⟩,⟨Z2281,Z6833,Z2281,Z2281⟩,⟨Z3593,(R Z7678 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z606,(R (R Z5184 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1534 93),Z6252,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,(R (R Z7071 u16 16) u80 80),Z2522,Z2522⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4459 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),Z5547,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u104 Z1862 104),Z6494,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2840,Z7395,Z2840,Z2840⟩⟩,⟨⟨Z331,Z4799,Z331,Z331⟩,⟨Z1215,Z5768,Z1215,Z1215⟩,⟨Z2198,(R (R Z6749 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3326,(R Z7503 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z522,(R (R Z5009 u60 60) u124 124),Z522,Z522⟩,⟨(R u20 Z1424 20),Z6064,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2319 109),Z6872,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3653,Z7780,Z3653,Z3653⟩⟩,⟨⟨Z671,(R (R Z5244 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1627 u16 16),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3979⟩⟩,⟨⟨⟨Z174,Z4563,Z174,Z174⟩,⟨Z1108,Z5611,Z1108,Z1108⟩,⟨(R (R u39 Z2000 39) u40 40),Z6560,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2893,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4823 u60 60) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1323,(R (R Z5847 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2230,(R (R Z6786 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3434,(R Z7568 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z556,(R (R Z5070 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1480 29),Z6136,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2336 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3716⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5298,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1733,Z6350,Z1733,Z1733⟩,⟨(R u113 Z2612 113),Z7163,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4184 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z5467,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1818,Z6414,Z1818,Z1818⟩,⟨Z2731,Z7241,Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4699 u60 60) u124 124),Z247,Z247⟩,⟨Z1154,(R Z5675 u102 102),Z1154,Z1154⟩,⟨(R u109 Z2122 109),Z6658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3011 63),(R (R Z7451 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z472,(R (R Z4895 u60 60) u124 124),Z472,Z472⟩,⟨Z1368,(R Z5982 u88 88),Z1368,Z1368⟩,⟨Z2260,Z6813,Z2260,Z2260⟩,⟨Z3534,(R Z7645 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R Z587 u16 16),Z5153,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z6208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z6992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z5515,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1849 104),(R Z6458 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2787,(R Z7308 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u102 102),Z4754,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1200,(R (R Z5723 u102 102) u126 126),Z1200,Z1200⟩,⟨Z2176,Z6725,Z2176,Z2176⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7479 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z502,(R Z4964 u126 126),Z502,Z502⟩,⟨Z1408,Z6020,Z1408,Z1408⟩,⟨(R Z2291 u124 124),Z6842,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3620,Z7699,Z3620,Z3620⟩⟩,⟨⟨(R Z613 u80 80),Z5211,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1565 29),Z6268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4516,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),Z5566,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6512,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u64 Z2845 64),(R (R Z7402 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z343,Z4806,Z343,Z343⟩,⟨Z1221,(R Z5784 u126 126),Z1221,Z1221⟩,⟨(R Z2210 u47 47),Z6761,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3337,(R Z7509 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z539,Z5036,Z539,Z539⟩,⟨Z1440,Z6082,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z6887,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3674,Z7818,Z3674,Z3674⟩⟩,⟨⟨(R Z695 u16 16),Z5254,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6312 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R Z7111 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3995⟩⟩,⟨⟨⟨Z185,(R Z4584 u126 126),Z185,Z185⟩,⟨Z1117,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1117,Z1117⟩,⟨(R u104 Z2073 104),Z6578,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4835 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1330,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1330,Z1330⟩,⟨Z2236,(R (R Z6790 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3455,(R Z7576 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z561,(R (R Z5099 u60 60) u124 124),Z561,Z561⟩,⟨(R u93 Z1486 93),Z6149,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3725⟩,⟨⟨(R Z773 u80 80),(R (R Z5307 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1759 u102 102),Z6360,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2616 113),Z7177,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4087 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25354 ok25354)
