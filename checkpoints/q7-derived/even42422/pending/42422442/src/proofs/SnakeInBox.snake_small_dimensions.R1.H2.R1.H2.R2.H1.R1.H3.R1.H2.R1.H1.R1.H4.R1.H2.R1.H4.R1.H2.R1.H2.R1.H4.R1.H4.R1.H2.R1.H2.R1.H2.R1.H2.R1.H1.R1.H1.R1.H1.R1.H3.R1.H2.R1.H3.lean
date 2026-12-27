import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 990895282651873420) (lf 8855401012569777553438) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027664485213765386246) (lf 118756383326216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 1108019662040252486) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133852274697) (lf 810742501865848876) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386380) (lf 8707601870102859120652) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1657386792662171728)) (node (node (lf 87420906365067) (lf 900799095143464976) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 1130504670935449612) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 135251071254566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 131951596797976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548467) (lf 1130533259983028262) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 8560172045895129923620) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 1335443) (lf 1080971122617221136) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1008905279020367912) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 1098969577670623240) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 1153051261475323992) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900803498022609030) (lf 1080963977066709046) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906218125) (lf 131953475846196) (lf 15906218125) (lf 15906218125)) (node (lf 130856783528134) (lf 108861181181966) (lf 130856783528134) (lf 130856783528134)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 8264961079325340647440) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 16845537300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794713) (lf 135253084520516) (lf 794713) (lf 794713)) (lf 3522833)) (node (node (lf 7895918115861830975622) (lf 8855211860285916020764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 1130531062973005892) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 8707691956389057855526) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 711654507528044572) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 16107044904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 1153030365385375752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584194637)) (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971431) (lf 8265105227498765598796) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716465226405969936) (lf 8560027921910960783380) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 135805189939383)) (node (node (lf 12013723795) (lf 8264843990133075312664) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 2056272) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866572952) (lf 129756868477016) (lf 123159866572952) (lf 123159866572952)) (lf 3440927)) (node (node (lf 10330573028832560971784) (lf 7896125283639350624284) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292335) (lf 138005219033168) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 8560262128882793775160) (lf 1990851) (lf 1990851)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 774708756708950046) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 8265060173910305767468) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 91268860657676) (lf 1663051) (lf 1663051)) (lf 1080994217999302828)) (node (node (lf 112710479093893) (lf 702640709391581200) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 828747552714588168) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 107763145932836) (lf 48934106488855) (lf 48934106488855)) (lf 3113020)) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655833) (lf 747687708499165220) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 7231871364596804927524) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 237595) (lf 8264916051025648255006) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 140754334695542) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 140750642348100) (lf 16443547845) (lf 16443547845)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 10551960965571011592206) (lf 131951999451166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 135249057988616) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 140751984590928) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 918841537910636588) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 747674509326467084) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363565)) (node (node (lf 10671497359) (lf 9664004112) (lf 10671497359) (lf 10671497359)) (node (lf 103916265447589) (lf 1130531059214909452) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 118759604551736) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 87421443301511) (lf 8264852999531353325596) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 1130511270958104632) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 9076689887159191650340) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342661))) (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 1008906378532012072) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 8707691939896383438856) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1108019664321953896) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 918844280247222339) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 8265105215404137693238) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 17181032462) (lf 130856783495310) (lf 130856783495310)) (lf 16309182643)) (node (node (lf 1225023080250834952) (lf 8265042144118633463824) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772796967) (lf 16845553686) (lf 31339772796967) (lf 31339772796967)) (node (lf 729113) (lf 127556637229126) (lf 729113) (lf 729113)) (lf 3277079)) (node (node (lf 7896026205551422750854) (lf 8264925057125391384604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 1130538759554515012) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 882796791798988838) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 783715955829489692) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 7379508371979579588652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 1107960283043332104) (lf 128107668906183) (lf 128107668906183)) (lf 7315497005)) (node (node (lf 86321394720907) (lf 15033983072) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433773) (lf 131955086458956) (lf 1433773) (lf 1433773)) (node (lf 942163) (lf 108861718052886) (lf 942163) (lf 942163)) (lf 1112522164304265398)) (node (node (lf 1946329107) (lf 86871619387416) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 16846225512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297153620230170) (lf 17181638744) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3195173)) (node (node (lf 101715094462601) (lf 8855401011470265925660) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105535) (lf 140751985139800) (lf 2105535) (lf 2105535)) (node (lf 7047258181) (lf 1099005864776106040) (lf 7047258181) (lf 7047258181)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 900806791725080606) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 8855401020266358947884) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 118756651761676) (lf 13758980235) (lf 13758980235)) (lf 1648379043718709350)) (node (node (lf 7526974222789667537028) (lf 7379400270195359711248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 137997836746760) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 127554355527716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248944352)) (node (node (lf 810733704834072708) (lf 98966247473176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825541145) (lf 891802896575283236) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 8707610890496253411364) (lf 15101305037) (lf 15101305037)) (lf 3457327)) (node (node (lf 1302683) (lf 8855220868584682405918) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 8707493781512778776584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1153051260133146692) (lf 7047274567) (lf 7047274567)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 684626312694005776) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 1080958476085461032) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503777927) (lf 7969732104954111623176) (lf 15503777927) (lf 15503777927)) (node (lf 7584161865) (lf 140753058463824) (lf 7584161865) (lf 7584161865))) (node (node (lf 110511187370119) (lf 13087637548) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238057828838834188) (lf 7527172400960118521908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464516) (lf 140746884251660) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17248952559)) (node (node (lf 10671480967) (lf 8264916043329066860560) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 10403037198) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 135252279214136) (lf 5973401673) (lf 5973401673)) (lf 3244301)) (node (node (lf 118207768879239) (lf 918820090991149084) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 1130531062167699512) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 1098997067340775460) (lf 141302345490649) (lf 141302345490649)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 900803493190197272) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1080973869248479272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 882780299124572168) (lf 57730333745221) (lf 57730333745221)) (lf 16040943819)) (node (node (lf 13624270987) (lf 13423370312) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 44535388905489) (lf 90169885884436) (lf 44535388905489) (lf 44535388905489)) (lf 134706416615604)) (node (node (lf 9731940489) (lf 8855355968876922372112) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 16845684774) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 14496235600) (lf 123709622509769) (lf 123709622509769)) (lf 3375389)) (node (node (lf 31337759301641) (lf 7896017197248293535772) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1130531063107223622) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 8707908129171172032550) (lf 1876131) (lf 1876131)) (lf 3490133))) (node (node (node (lf 1105927) (lf 918823944650850332) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652258) (lf 8855247897879028072492) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502109321) (lf 8707908112678497615880) (lf 119310502109321) (lf 119310502109321)) (lf 132507057823949)) (node (node (lf 112710479093899) (lf 5756068777307456864272) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174669969) (lf 131956428636256) (lf 16174669969) (lf 16174669969)) (node (lf 186922882973764) (lf 16375791638) (lf 186922882973764) (lf 186922882973764)) (lf 7986683961)) (node (node (lf 3557007381) (lf 10200875032) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 16846274670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 135255768875116) (lf 2056413) (lf 2056413)) (lf 3211559)) (node (node (lf 119307280490633) (lf 900806791724859422) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105529) (lf 138005085749352) (lf 2105529) (lf 2105529)) (node (lf 6778560549) (lf 140753864425528) (lf 6778560549) (lf 6778560549)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 131952938975276) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535388921925) (lf 16375709708) (lf 44535388921925) (lf 44535388921925)) (lf 16175194287)) (node (node (lf 7527046286980976582788) (lf 6346391609265000529936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 1130534357481406472) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 135250937036836) (lf 122610110881991) (lf 122610110881991)) (lf 3219847)) (node (node (lf 47830433718291) (lf 8265042148516679974936) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416622745) (lf 1130534359360454692) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7969822192339821985828) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1279055281468424212) (lf 98966650126366) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125907840311429) (lf 6789077433839769534472) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798663) (lf 1044943972181082182) (lf 7986798663) (lf 7986798663)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 900799095143686160) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 11677319208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 1153011673687425032) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807456308923179341512744) (lf 1099005866923589720) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 684626317392527492) (lf 963865988708352046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185293) (lf 112162266251316) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472097415308) (lf 82472901722126) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17248952553)) (node (node (lf 1187857) (lf 8855220860888101011472) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 1130511268139532302) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 118760409858116) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 100615985488007) (lf 10469310492) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 140754334187576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1153051257985663012) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 13690830888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852041) (lf 1153029265873731592) (lf 48933703852041) (lf 48933703852041)) (lf 1941613)) (node (node (lf 24740957888523) (lf 13690830883) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745419407) (lf 8855401035659521736776) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192777) (lf 135249863294996) (lf 62128917192777) (lf 62128917192777)) (lf 7986896951)) (node (node (lf 82814444134824463330082835) (lf 123154966773776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 16845930564) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 1998928) (lf 123159866687688) (lf 123159866687688)) (lf 3490077)) (node (node (lf 48932092846101) (lf 8264961085922410414108) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228243487) (lf 138003205521488) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1044936275599687736) (lf 1892515) (lf 1892515)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 8855256905078282829868) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 78074720927756) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080994218402152620)) (node (node (lf 95118293082253) (lf 6641512492847125954576) (lf 95118293082253) (lf 95118293082253)) (node (lf 1974417) (lf 16845438984) (lf 1974417) (lf 1974417)) (node (lf 186922882859028) (lf 8560027923010472411158) (lf 186922882859028) (lf 186922882859028)) (lf 2056435)) (node (node (lf 86321931657349) (lf 8855211858086892765208) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 16510050422) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 16510779510) (lf 2056415) (lf 2056415)) (lf 3457321)) (node (node (lf 972861642219094152) (lf 10603528222) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 140754334613612) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 8707755023276515573828) (lf 15638241445) (lf 15638241445)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 95668450738216) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 100067235512366) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 7231862344203410636812) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946257)) (node (node (lf 25840603750407) (lf 8855148803294062952464) (lf 25840603750407) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 1130484879725854732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 11140726822) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)) (node (node (lf 30238650327059) (lf 8265105198911463276568) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 1130504672680280102) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 9076626836764408348708) (lf 15101321431) (lf 15101321431)) (lf 3506491)) (node (node (lf 121506572181645) (lf 109961766567966) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 101164197019656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1098997069622476870) (lf 16577798375) (lf 16577798375)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 8117414155484147122316) (lf 117658348077086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 127552476479496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1044953867785797712) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926082057) (lf 819749701120606252) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 8855401021365870575662) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 8781388846397831544844) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1657386792662138960)) (node (node (lf 96216999387275) (lf 918813493921382416) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 1130511268005314572) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 17181229094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 87421443301523) (lf 6346391615862070296604) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 1130534359494672422) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 7969885242734605287460) (lf 1826975) (lf 1826975)) (lf 3227973))) (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1080962874132037672) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 1153012773199069192) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1108019663248212056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 900803498022609028) (lf 12215148598) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 7527172402059630149686) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 9530114062) (lf 122059348295822) (lf 122059348295822)) (lf 16443662547)) (node (node (lf 1224988445433233416) (lf 100065222246416) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857884217955877012) (lf 1130522263658627092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 17181474884) (lf 6510288921) (lf 6510288921)) (lf 3490067)) (node (node (lf 7896026205551489900690) (lf 94568469331996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499757) (lf 1130533261996294212) (lf 499757) (lf 499757)) (node (lf 827427) (lf 1098979475288686630) (lf 827427) (lf 827427)) (lf 3178833))) (node (node (node (lf 13221568645) (lf 89620666974236) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 7895990184446622285868) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 972852292208951304) (lf 119310502125765) (lf 119310502125765)) (lf 7584194605)) (node (node (lf 42334217805837) (lf 14362894422) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 117661435084876) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078722576) (lf 90170020102166) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 135805928259798)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 14496784472) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 130856380121176) (lf 778323) (lf 778323)) (lf 3473695)) (node (node (lf 84122774184073) (lf 8855355975473992138780) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 17181925456) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 8781623057767711047736) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 783715955963707422) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 8855355984270085161004) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 101164465455116) (lf 7181279307) (lf 7181279307)) (lf 1957999)) (node (node (lf 112711552835717) (lf 6346382602065745772560) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 1130504670667014152) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 108862657576996) (lf 65426915254295) (lf 65426915254295)) (lf 25502253116)) (node (node (lf 702645114753925252) (lf 7379508360984463310872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638497305) (lf 1130494776941264932) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 7305658340891777351716) (lf 2056395) (lf 2056395)) (lf 3506477)) (node (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 8560262135479863541828) (lf 16443547813) (lf 16443547813)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399830) (lf 810742494416699432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 17180983304) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1062977062656868432) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209030) (lf 1080958479508570156) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068316684945203691532) (lf 131953073193006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 7969822179145682452492) (lf 130306960629957) (lf 130306960629957)) (lf 16175194349)) (node (node (lf 11745239183) (lf 6420241635954756255760) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447573) (lf 1130533258238197772) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 127555697705016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 100615985504407) (lf 86871887822876) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 138001057972280) (lf 1564827) (lf 1564827)) (node (lf 193520556818520) (lf 1153030367264423972) (lf 193520556818520) (lf 193520556818520)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 734172511369134104) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 12214255656) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852101) (lf 1098979473275420680) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 140753864818792) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 963880277192015939) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770662473870) (lf 7969732108252646506510) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443654372)) (node (node (lf 79724190736521) (lf 8855337954478412857360) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 16845668388) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 16376184902) (lf 6510288969) (lf 6510288969)) (lf 3375385)) (node (node (lf 1253401) (lf 8855220867485170778140) (lf 1253401) (lf 1253401)) (node (lf 1548445) (lf 140754334285892) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 1044926379995037734) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 819744752848519196) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 140746615816200) (lf 119310502125705) (lf 119310502125705)) (lf 110016382146554406048989228)) (node (node (lf 95117487743115) (lf 16107462768) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174669997) (lf 8855446079352376918102) (lf 16174669997) (lf 16174669997)) (node (lf 14430134419) (lf 10066984982) (lf 14430134419) (lf 14430134419)) (lf 135805122822326)) (node (node (lf 29139004497941) (lf 900803493189976088) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 15838576667) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 16376463464) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 119307280507017) (lf 117658213859356) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 140754334449752) (lf 1548473) (lf 1548473)) (node (lf 7047258149) (lf 1153049060304551992) (lf 7047258149) (lf 7047258149)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 918821190502998046) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 117659287601196) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925323) (lf 127552744914956) (lf 1925323) (lf 1925323)) (lf 13503521126143666995246)) (node (node (lf 7527046280383705464964) (lf 7526974222785304559632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1044920334828765192) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 129753378816036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 810733705035423876) (lf 8264961083723387158552) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639157) (lf 1130512369127571492) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1098969579549671460) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 78074452492296) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1108019661906034756) (lf 7047274535) (lf 7047274535)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 702640711203520528) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 11543085096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 8560027915313891016712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161833) (lf 134156257165392) (lf 7584161833) (lf 7584161833))) (node (node (lf 84122371432581) (lf 810743601377476654) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234469) (lf 7896107282434980642868) (lf 11611234469) (lf 11611234469)) (node (lf 990904631520952460) (lf 8707836057283482812428) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419347177)) (node (node (lf 11745222791) (lf 8855211853688846254096) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 16845488142) (lf 134702591025301) (lf 134702591025301)) (node (lf 729175) (lf 17181376568) (lf 729175) (lf 729175)) (lf 3293453)) (node (node (lf 118209782161559) (lf 963856087935942684) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 1130533261190987832) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 9076770951952484466724) (lf 141302345474265) (lf 141302345474265)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 918823944382414872) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 13422362664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (lf 16040943787)) (node (node (lf 13624500363) (lf 1080976071694614604) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 8855355999663247949896) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192781) (lf 101165002326036) (lf 62128917192781) (lf 62128917192781)) (lf 134706416615604)) (node (node (lf 79724123619464) (lf 112159850332176) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 12349300792) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 15570108496) (lf 123709622509721) (lf 123709622509721)) (lf 3391773)) (node (node (lf 48929945346057) (lf 8264952078723155656732) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1130533262130511942) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1153049059096592422) (lf 1925351) (lf 1925351)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 918820090991370268) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583015338118) (lf 98967589650476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 1099005861554880520) (lf 128106595131529) (lf 128106595131529)) (lf 132507057823917)) (node (node (lf 86321394720901) (lf 684626310882066448) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417361) (lf 1130480481410842632) (lf 1417361) (lf 1417361)) (node (lf 1531272257321074708) (lf 135249997512726) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 7047159865)) (node (node (lf 86321931657363) (lf 6420241640352802766872) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 1999003) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 17181802604) (lf 1810587) (lf 1810587)) (lf 3309863)) (node (node (lf 119309428007061) (lf 963857187447570462) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750240579768) (lf 140754334580840) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906709733) (lf 891820483728162884) (lf 15906709733) (lf 15906709733)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7379508373079091216430) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 135249326424076) (lf 59928551710789) (lf 59928551710789)) (lf 1080995317913796782)) (node (node (lf 1171471) (lf 6420178585559972954128) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 138005084962824) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 17181212708) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717040857240) (lf 134151424737307) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338135) (lf 8560118002699601379364) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 1279055281468424204) (lf 8855256897381701435422) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1026932878649893058) (lf 9076473698983914684424) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798631) (lf 1062958370958999622) (lf 7986798631) (lf 7986798631)) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 918841536031588368) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 900818886352863272) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 6789149491433807593480) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 9076843038133824847960) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379382255801213173892) (lf 1008901984982138926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 8265105214304626065460) (lf 15906218149) (lf 15906218149)) (node (lf 13624729743) (lf 90169483231246) (lf 13624729743) (lf 13624729743)) (lf 1153054011731837160)) (node (node (lf 9346855575561) (lf 95667175669776) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 1130531059349127182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 127556503011396) (lf 48934106505241) (lf 48934106505241)) (lf 3375377)) (node (node (lf 118208171532423) (lf 6420241642551826022428) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 1130512371275055172) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 828753596270444582) (lf 140752589668572) (lf 140752589668572)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049378) (lf 1008923970718318632) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874249) (lf 891787498379329544) (lf 57729796874249) (lf 57729796874249)) (lf 62129722712141)) (node (node (lf 24740957921293) (lf 13691543628) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 17181081620) (lf 53331750363153) (lf 53331750363153)) (lf 7986667575)) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 13288824902) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687640) (lf 16509747280) (lf 123159866687640) (lf 123159866687640)) (lf 3522845)) (node (node (lf 48932092846089) (lf 100066027552796) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 138004279394384) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 134152767275064) (lf 1990891) (lf 1990891)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 22542605918217) (lf 100067101294636) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 6051198665889813790732) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8855504637150434525356)) (node (node (lf 112710479126669) (lf 7895891089861657165840) (lf 112710479126669) (lf 112710479126669)) (node (lf 131953073684624) (lf 738675560167014408) (lf 131953073684624) (lf 131953073684624)) (node (lf 1761367) (lf 9076536757075279380502) (lf 1761367) (lf 1761367)) (lf 2056427)) (node (node (lf 99516339658901) (lf 94568200896536) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 16846340214) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 2097396) (lf 1826971) (lf 1826971)) (lf 3375405)) (node (node (lf 972878684850667668) (lf 6420241643651337650206) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 680003) (lf 138005085798510) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 972885277557784644) (lf 16443613413) (lf 16443613413)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 112163272884264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 7527172397661583638574) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 7305649320498383061004) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913489)) (node (node (lf 9961376916589078724614) (lf 86871082516496) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11363464596172608782372) (lf 10403020812) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 118758396592166) (lf 135804116164807) (lf 135804116164807)) (lf 3416479)) (node (node (lf 47832447049751) (lf 8855401009271242670104) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 1130511269750145062) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 1153022670682914852) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 7896125284738862252062) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026932878448541828) (lf 107761266884616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 8707908146763358076998) (lf 15638257863) (lf 15638257863)) (lf 3449251))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 8855446048566051340318) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 129751499767816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 134154914824272) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760533807327459983364) (lf 900814488306475052) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 117659421818926) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531337228) (lf 1098968478427414540) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1657386792527921232)) (node (node (lf 9731956875) (lf 1008885487810969616) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 1130512367516958732) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 108863999754296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 100615582834835) (lf 7379409283991684235292) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 138005085208614) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 8560181053094384680996) (lf 1843297) (lf 1843297)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 12080021544) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 7969822176946659196936) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582792) (lf 140753864687704) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1138699) (lf 12214362166) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 118756785979406) (lf 130855441318030) (lf 130855441318030)) (lf 16443662515)) (node (node (lf 1225023080250851340) (lf 7527172381168909221904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 138005085061140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729161) (lf 13288210502) (lf 729161) (lf 729161)) (lf 3162391)) (node (node (lf 7896026202252887867526) (lf 6715398554930970476572) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499741) (lf 1130534361507938372) (lf 499741) (lf 499741)) (node (lf 843843) (lf 9076626837863919976486) (lf 843843) (lf 843843)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 774708756574732316) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 8855220876281263800364) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 1044909887320621064) (lf 128106595147973) (lf 128106595147973)) (lf 62129722466349)) (node (node (lf 81000833945388945089052676) (lf 15033172003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458746023) (lf 8855446073854818779212) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 91269531746326) (lf 1728595) (lf 1728595)) (lf 135805928259766)) (node (node (lf 7748434236364146507923) (lf 6420178589958019465240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 16846094424) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 16376332376) (lf 778315) (lf 778315)) (lf 3522847)) (node (node (lf 101715094462613) (lf 112160655638556) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 1130531064315183192) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1098997068682952760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 819744752982736926) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 112161729380396) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679563) (lf 107761535320076) (lf 1679563) (lf 1679563)) (lf 62129856929839)) (node (node (lf 112711552966797) (lf 6420169578360718196752) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 1130511267736879112) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 11006509092) (lf 65426780905495) (lf 65426780905495)) (lf 25502253116)) (node (node (lf 810733705035423890) (lf 7896017195049270280216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825639465) (lf 828752501791981604) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 7969741127546529169444) (lf 1663131) (lf 1663131)) (lf 3359023)) (node (node (lf 221203) (lf 7895990176750040891422) (lf 221203) (lf 221203)) (node (lf 1613893) (lf 7231754255613330292744) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1153040265016705092) (lf 15369543845) (lf 15369543845)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399822) (lf 918828887084204072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503909063) (lf 6125057697579801018376) (lf 15503909063) (lf 15503909063)) (node (lf 7584161895) (lf 134155988697168) (lf 7584161895) (lf 7584161895))) (node (node (lf 79791760605869320014209028) (lf 1080958476085649452) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068532865973856059428) (lf 8264961099116549947444) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 1098979473543856140) (lf 121509793800333) (lf 121509793800333)) (lf 141303419363561)) (node (node (lf 10671480971) (lf 7379472327789397770256) (lf 10671480971) (lf 10671480971)) (node (lf 134702859493557) (lf 138005084995596) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 129754720993336) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 118208171548823) (lf 774704900767809564) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 1130522266074546232) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 8560262117887677497380) (lf 193520556818512) (lf 193520556818512)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 702645109250031640) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 918844280247222312) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 1153022668803866632) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535279146) (lf 140753999134838) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13624254603) (lf 1080973869248479299) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 8855446061760190873654) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 1098969578073276430) (lf 53331750395977) (lf 53331750395977)) (lf 134706416615604)) (node (node (lf 9731956877) (lf 109960827043856) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 11140382747) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 135253218738246) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 13745439023113) (lf 95667980976156) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 138001997496390) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 140748629082150) (lf 1990885) (lf 1990885)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 900805692213452828) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7896017206044386557996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 8560262102494514708488) (lf 128106595147913) (lf 128106595147913)) (lf 132507057873101)) (node (node (lf 112709673787531) (lf 16107044931) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (node (lf 1089988771729391762) (lf 118757322850326) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986815065)) (node (node (lf 1946361877) (lf 1008889885857480728) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 15838961772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 135255500439656) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 119309428007063) (lf 123155772080156) (lf 119309428007063) (lf 119309428007063)) (node (lf 17248526521) (lf 1130533264412213352) (lf 17248526521) (lf 17248526521)) (node (lf 7315693637) (lf 1099008063799394360) (lf 7315693637) (lf 7315693637)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 1080950779504255006) (lf 13355786375) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 8855446056262632734764) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663115) (lf 129751768203276) (lf 1663115) (lf 1663115)) (lf 16175194347)) (node (node (lf 7527046286980976582794) (lf 8855139796094808195088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 1130531058946473992) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 130852890460196) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1044925283906158628) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832738461) (lf 1153012775078117412) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 1269899) (lf 7379508364282998194206) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 81372987424776) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 140753864523844) (lf 7449927751) (lf 7449927751)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 878287698908119056) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 900815587817930792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 8707601867903835865096) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 140753326932048) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370117) (lf 819750800632234030) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234445) (lf 109963242962996) (lf 11611234445) (lf 11611234445)) (node (lf 1062962225558880396) (lf 1153051256375050252) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177961)) (node (node (lf 11745353871) (lf 94567664025616) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 1130494775464869902) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401625) (lf 108864805060676) (lf 5973401625) (lf 5973401625)) (lf 3162383)) (node (node (lf 100615985488019) (lf 1008892084880736284) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 1130534360702631992) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 8707908128071660404772) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 918817891968114712) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1008918473160097832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187)) (node (node (lf 7453250302387237781643) (lf 1080976068271767619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 112163608428616) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 118757188632596) (lf 53331750395921) (lf 53331750395921)) (lf 16443539636)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 16845832248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441666201) (lf 15838576720) (lf 119311441666201) (lf 119311441666201)) (lf 3440925)) (node (node (lf 31337759285257) (lf 98966515908636) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1130534361642156102) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 7969876246530466807864) (lf 1990887) (lf 1990887)) (lf 3359063))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981061849222) (lf 7527091331768779194412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 1153049057083326472) (lf 128107668906121) (lf 128107668906121)) (lf 132507057627309)) (node (node (lf 95117487743109) (lf 6346364587667236257808) (lf 95117487743109) (lf 95117487743109)) (node (lf 1974445) (lf 1130481580922486792) (lf 1974445) (lf 1974445)) (node (lf 186922882973716) (lf 17181098006) (lf 186922882973716) (lf 186922882973716)) (lf 206716105588792)) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 2056436) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 135255903092846) (lf 1827027) (lf 1827027)) (lf 3326247)) (node (node (lf 119309428007049) (lf 1008893184392364062) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 1130534364192292972) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 7969885260326791331908) (lf 16443580645) (lf 16443580645)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 94568939094056) (lf 11208417415) (lf 11208417415)) (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 17181016076) (lf 59928820162629) (lf 59928820162629)) (lf 1974385)) (node (node (lf 25840603766799) (lf 7526983229984559317008) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 140754333794312) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 101166210285606) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 47830836387863) (lf 7896125281440327368728) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 138005085192228) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 8707691955289546227748) (lf 6510338079) (lf 6510338079)) (lf 3440955)) (node (node (lf 10478020865789331144716) (lf 100066161770526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 918844288368394372) (lf 90169080578056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6912794663) (lf 140750776565830) (lf 6912794663) (lf 6912794663)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 963849490866397200) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 918833285130780712) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 7969741112153366380552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 1153049062452035672) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992653) (lf 117659824472116) (lf 12684992653) (lf 12684992653)) (node (lf 14966907023) (lf 91268994875406) (lf 14966907023) (lf 14966907023)) (lf 1990771)) (node (node (lf 44531361898509) (lf 7379508356586416799760) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 1130533258372415502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 129755526299716) (lf 5973401625) (lf 5973401625)) (lf 3408145)) (node (node (lf 118209782210711) (lf 6641602571436743295004) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 138001863278660) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668568) (lf 7969822193439333613606) (lf 140752589668568) (lf 140752589668568)) (lf 3440973))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 14362001448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 7969885227341442498568) (lf 57730333745161) (lf 57730333745161)) (lf 62129722712109)) (node (node (lf 42333143965709) (lf 13690830915) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 123158724870216) (lf 16040452239) (lf 16040452239)) (node (lf 62127843385361) (lf 7231862348601457147924) (lf 62127843385361) (lf 62127843385361)) (lf 13798700558169410289718)) (node (node (lf 12013707411) (lf 6346382606463792283672) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 16845946950) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 2097232) (lf 119311374549144) (lf 119311374549144)) (lf 3359007)) (node (node (lf 10330573028832560988180) (lf 7527172387765978988572) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564847) (lf 138004547862608) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1107986671322398776) (lf 1925315) (lf 1925315)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258696) (lf 6051207673089068548108) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080994218401956012)) (node (node (lf 112711552868493) (lf 8855121781696298680336) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 747682759421771784) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 91270471270436) (lf 48934106587207) (lf 48934106587207)) (lf 3113068)) (node (node (lf 99516071190661) (lf 7895990173451506008088) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 2097307) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 17181884534) (lf 1728715) (lf 1728715)) (lf 3391789)) (node (node (lf 972878684850667656) (lf 7527046288075924013086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 138005220065398) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1044942872669454404) (lf 15906676933) (lf 15906676933)) (lf 3309929))) (node (node (node (lf 1122313) (lf 1335336) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 7896107279136445759534) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 7969732107153134878732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129722695761)) (node (node (lf 9961448974183116652550) (lf 774698303698042896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11363464596172608782356) (lf 16845471756) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804653068487) (lf 127554489745446) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455200006170) (lf 1044926383417786406) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 7305793448880598712356) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 8265060166213724373022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1099005865715630150) (lf 15638257831) (lf 15638257831)) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551816850382935736334) (lf 123155906297886) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14430052551) (lf 16375676936) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 1108004263508508752) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 918828892922937388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 8855446057362144362542) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 1153011673955860492) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107241)) (node (node (lf 9731956871) (lf 1080943082922639376) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 137998105182220) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076770979996205891734) (lf 12348686392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 118207768879251) (lf 7895918118056491204636) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 140754334040102) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 1098987171735978020) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293509))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 900819985864507432) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8560117987306438590472) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033566408) (lf 1153051262549065832) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 135249460641806) (lf 130856783528078) (lf 130856783528078)) (lf 16577880275)) (node (node (lf 1225023080250851336) (lf 7896107262643771342864) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 1130538756333289492) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 118760544075846) (lf 5973286937) (lf 5973286937)) (lf 3211543)) (node (node (lf 7896026205551489900678) (lf 7895990175650529263644) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548469) (lf 138005085454404) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 1153022670817132582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 878296495806578716) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 1062924286098538504) (lf 110514274869385) (lf 110514274869385)) (lf 7315693613)) (node (node (lf 81000834017446539126980612) (lf 15033172035) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 712787) (lf 107762206408726) (lf 712787) (lf 712787)) (lf 135805928128694)) (node (node (lf 1220629) (lf 7895918115857467949080) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 15570526312) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 135254426697816) (lf 778267) (lf 778267)) (lf 3178789)) (node (node (lf 119307280507029) (lf 8265105201110486532124) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564857) (lf 138005085618264) (lf 1564857) (lf 1564857)) (node (lf 7315726437) (lf 8707908139066776682552) (lf 7315726437) (lf 7315726437)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 900806791724818462) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 8265105209906579554348) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 9395896332) (lf 15772262603) (lf 15772262603)) (lf 62129856897071)) (node (node (lf 6346382602072256233604) (lf 6641530507245635469328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 1130512367248523272) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 118758262374436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248952545)) (node (node (lf 810731505810817156) (lf 8264952076524132401176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 1130504672546062372) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 8560036937906308562980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408175)) (node (node (lf 1286299) (lf 8264925058224903012382) (lf 1286299) (lf 1286299)) (node (lf 5167980613) (lf 630578719991365640) (lf 5167980613) (lf 5167980613)) (node (lf 7449944167) (lf 8707908145663846449220) (lf 7449944167) (lf 7449944167)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 1008900880973791272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430036103) (lf 6789140484234552836104) (lf 14430036103) (lf 14430036103)) (node (lf 7047274537) (lf 1108013059601662032) (lf 7047274537) (lf 7047274537))) (node (node (lf 84122371432583) (lf 11544059948) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059404) (lf 100067638165556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1044912086343876620) (lf 130305886822541) (lf 130305886822541)) (lf 16175194345)) (node (node (lf 11745222795) (lf 7527046280379342618640) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 1130538755796418572) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 16376070200) (lf 6510288983) (lf 6510288983)) (lf 3195149)) (node (node (lf 100615582834823) (lf 783712100156768284) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 1044936279022436408) (lf 1466539) (lf 1466539)) (node (lf 193520556769360) (lf 8781623046772594769956) (lf 193520556769360) (lf 193520556769360)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 774708756306296856) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 963880277192015912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 7305793433487435923464) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235)) (node (node (lf 11476787339) (lf 13422362691) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 123157516910646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 1153012773601722382) (lf 62127843418185) (lf 62127843418185)) (lf 16443654324)) (node (node (lf 9731956873) (lf 8265060158517142978576) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508519) (lf 11141341222) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 17181491270) (lf 5973286937) (lf 5973286937)) (lf 3424537)) (node (node (lf 31337759301653) (lf 7527082315773431414812) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 1130522267014070342) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 8560262118987189125158) (lf 1876163) (lf 1876163)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 900827138327379996) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 8264952087519248678956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906181) (lf 1153040260990173192) (lf 128107668906181) (lf 128107668906181)) (lf 132507057873069)) (node (node (lf 95118293049483) (lf 16107724912) (lf 95118293049483) (lf 95118293049483)) (node (lf 1974447) (lf 131955757547606) (lf 1974447) (lf 1974447)) (node (lf 5973254165) (lf 127553416003606) (lf 5973254165) (lf 5973254165)) (lf 7986815033)) (node (node (lf 3556974613) (lf 1080947480969150488) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 16846258284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 17181769832) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 101715094446217) (lf 131951865233436) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105533) (lf 1130534363923857512) (lf 2105533) (lf 2105533)) (node (lf 7315693605) (lf 1108019661100728376) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 123156845821996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 130851279847436) (lf 1679437) (lf 1679437)) (lf 16175194343)) (node (node (lf 7527046286980775231620) (lf 85771570872336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 1130533257969762312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 16375906340) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 17044108140563) (lf 7896107267041817853976) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416639129) (lf 1130533259848810532) (lf 12416639129) (lf 12416639129)) (node (lf 123160135041180) (lf 7305739405685070168100) (lf 123160135041180) (lf 123160135041180)) (lf 3424567)) (node (node (lf 1286173) (lf 8264952079822667284510) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 82472499068936) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 972886377069412422) (lf 7449927719) (lf 7449927719)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 878296495001272336) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 1080959575597105192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1098968478158979080) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 135256305746000) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 918829992434565166) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 8855355988668131672116) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097464460) (lf 140753864065036) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952557)) (node (node (lf 6420178585566483398790) (lf 8264925050528321617936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 1130504671069667342) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288983) (lf 13153992772) (lf 6510288983) (lf 6510288983)) (lf 3211535)) (node (node (lf 118208171532435) (lf 1080949679992406044) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 138005085356088) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 1153049058962374692) (lf 123709958095064) (lf 123709958095064)) (lf 3408201))) (node (node (node (lf 2483200005) (lf 918841536568459288) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1080976068271767592) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 8707745983091911983112) (lf 57730333810761) (lf 57730333810761)) (lf 9224444023324234301610)) (node (node (lf 1155085) (lf 1080976073842098252) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8265105225299742343240) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418129) (lf 129752305074196) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 1543675923) (lf 8855446040869469945872) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 13154607172) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622395033) (lf 15972810832) (lf 123709622395033) (lf 123709622395033)) (lf 3473693)) (node (node (lf 48929945329673) (lf 7896026204447548293148) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 138005085470790) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 972878680488017976) (lf 1892547) (lf 1892547)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 1080949679992627228) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 140753864032264) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080994218402152652)) (node (node (lf 112709673787525) (lf 6420151563962208682000) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174653585) (lf 10402988040) (lf 16174653585) (lf 16174653585)) (node (lf 186922480205844) (lf 6789140491931134230550) (lf 186922480205844) (lf 186922480205844)) (lf 206715166064696)) (node (node (lf 99516339626131) (lf 8264916047727113371672) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 16509747227) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 17181818990) (lf 1827019) (lf 1827019)) (lf 3375401)) (node (node (lf 828746454143238280) (lf 1080950779504033822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 138005085782124) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 107213926793256) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 7527091332868290822190) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 6125057699778824273932) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946281)) (node (node (lf 25840603750411) (lf 8264852992934283558928) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 1130481581190922252) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 108862791794726) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 499739) (lf 140754334023716) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 1098979475154468900) (lf 6376054815) (lf 6376054815)) (lf 3473723)) (node (node (lf 103914386137229) (lf 7896107270340352737310) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 8560262136579375169606) (lf 16040927463) (lf 16040927463)) (lf 3277175)))) (node (node (node (node (lf 1597579) (lf 1080943082922860560) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 963869282075574312) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 8560036922513145774088) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957033582820) (lf 1099008065946878040) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 900803497552822404) (lf 12080144436) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906349229) (lf 123157382692916) (lf 15906349229) (lf 15906349229)) (node (lf 16040648847) (lf 101164599672846) (lf 16040648847) (lf 16040648847)) (lf 1666396741031313458)) (node (node (lf 44531361898505) (lf 98965710602256) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759956) (lf 140754333843470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 16376168516) (lf 6510288969) (lf 6510288969)) (lf 3457297)) (node (node (lf 6715326495144419672198) (lf 7895981168451274506268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499765) (lf 1130522266879852612) (lf 499765) (lf 499765)) (node (lf 140752589652184) (lf 8560118003799113007142) (lf 140752589652184) (lf 140752589652184)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 734173611149213724) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 15033172008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 8560181037701221892104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129722662957)) (node (node (lf 42334217707533) (lf 13691805772) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218744414351) (lf 131954818023496) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 7969732111551181389844) (lf 62128917192721) (lf 62128917192721)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 6420169582758764707864) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1269840) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 127557845188696) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3408159)) (node (node (lf 10330573028832560988168) (lf 109961632350236) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564831) (lf 16846323792) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 140749837041720) (lf 1925283) (lf 1925283)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 89620801191966) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 7896125292435443646508) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874296242312) (lf 90169349013516) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1067481769849749676)) (node (node (lf 95118293049477) (lf 83572547584016) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 101166076067876) (lf 65426915254343) (lf 65426915254343)) (lf 25502253116)) (node (node (lf 99516339626117) (lf 8855220865286147522584) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655849) (lf 2097403) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403)) (lf 3440941)) (node (node (lf 972878684850651272) (lf 7895981169550786134046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 17181925620) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1062957271447371844) (lf 15906676901) (lf 15906676901)) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 783720904101576748) (lf 22541666230281) (lf 22541666230281)) (node (lf 15771984011) (lf 109962840309806) (lf 15771984011) (lf 15771984011)) (node (lf 12248998395249496195084) (lf 8560027917512914272268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1657386792662171752)) (node (node (lf 9961448981879765196806) (lf 783705503087001616) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11363464596172608667668) (lf 1130494775330652172) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804116066455) (lf 129753513033766) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 123155503644696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 1130531060959739942) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 7969876235535350530084) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 990895282651873428) (lf 112160789856286) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504451858498) (lf 9127460872) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1153049061244076102) (lf 16577847527) (lf 16577847527)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3e2eb86228be70c4c358432f8f1a388a046cf4f0109022e2f9832e8003022c000808c9ec7111430e4f61867e095274dc1c51d353d4e1ee8f529ebf3b1432b4f5d8d1e18927adc7330e7d3b5676a87809eb307dc0b44f53809a3d4a7abc5fd0d32187a7aac21d0bea092a74fc5fd1d3d3d4e22783f89ea31e4c7a082489e9f1c2c7a6c77b0f2a388a7a5c2bb1d393d260ea80a0853b0a7414a83989e8f39fc3c64f45801200547a1c31302cd3d063e187528ddb1bb43bf4f3f8bfe1fbc79ec5bb0ce513ce150848f01d513be27984ef0acd3cee75c87d89e730a740fb8f0c9e6f1964762c5bb0d5514261ef84471d89141e28385550a113cd635085e10b893cce2a084070a753cc62f08ec69c830f747204f2f8be213942024f2d81121c263e187089e57072c034809e86a71814036841286a30d441c383529e5300f409586ca9e4f17543114eab84363aaa792c1a503460034084809a8e331fd438c4f238b8216d4790c4f708253c7e0068009033d3c7610e825f04923b7c0444f1b8b8616d415c807104a51ca63f58728864b11540504321864a0e041904f198afe101c2804e7d80f239f265ac57b0b3532ce01e8099002603aa0d3c1a7196606dc68441a7836a06ec65a41a3834e00540d14f179e2e3c6467482651a153c66134826b19bd3c5e6018bf904ce2fd2722c21f008e08e235ac46509451abe35a85ad0d5d198600d80d11c89197633085ab0cb93c5605f8ea90c920a3c789c8090ec31fc43b040b18952128405881169e2309cc1574f0f8bca0902401c803100a1d9a786c0a901cd3c2e08680249e130f041a54f0782760682782c5a91e0716ac3394f018ab2128a3efc77b0fbd381637687d89b7736ec7064231843600cc14482309b7738143698dba9dff04ec0b34efd8152045a77dc57f0acd1b2e05480ea8d8f1b1c2da86ca9d770df475d88009cb307a472c85669df315a47574ef58a963bd277bc57b0b2e3bd62a784a08b3f0f742b483fa842f160c10b459d8b3e152c2ce476f8ff61dba779c6bb12d90f161ee85e107f508661e282188403079c1004ef1815203a2777c1ed03ce03a213cc22304f20092768c0591da10cbe197824a8f171c14376c6ed0f16100a776c0170b893bae0908d389c4717d4201c3d708050fce1ee83f29b9f373c3698e229dd30f5c03284049dcf0b941cc4ee583963a82771c04d02c53b8611086030b893b7e3a787049dbb050c27784cc9db715ec2514ed98c0601ac129427780ce09da76bc0870e931d2476ac7ff0e0d3b4e3a787d89da30f5c20180871d9f1e2c3fe87049d9b10ec2108ae69d972e5c17b8b249d93134440387ad8ff61eb2763c3dd08a23b1602183f89d871aa41cc46a78b8a1b6435385669d83176c34486590d5616d416486729d7f17dc30f4ebd8d4a1aaa75dc80f0ee11bee40186fb0f8e162a3fcc8070daa1bf637e87f887d30f541f443ff87ae0ffa75cc7fd0f153ade10d82309d6b1aac756c6d91d593ace1ea85c9085a0fa2758c5db0d553abe2bd85969d5b1a8c2b34eab85ee172c01b823284ef09dc057811681e304ec0b140ed81da002c0784e438786390a754c3a31d4f19243714ea583d2085a0b5c4eb0f721d020b2c165001a05aa051c21f0082178c188823e8143028c00480a09d4301a40504cf7809a0fd2378c7070ddf001c37886ee99431f24397c7fb0e5d0d262eb83f284af015402b805900a601447508ca1199233dc15c82211d3a34a412b86071a5a1b3c682833d049d095e74e8d2904423a7c12b8d0506921b3c6964ea38b9608c2750c12100aa332c090805700a601446518cf90572182474e8e851d3e34cc1a48d070d9e34ea74fc221067a095274ec2210bfa094a15fc0af057e045a707c2ed0731381e172834c9b7b381c6db8db90d9a36f2703ce071c061b447074e078da61b3c7034e9b827606923f3c7fd0fcd3a662f2804f07ed1e1e3e187869d2f1ffc3a44e95827a0e62749c4f50d9102d60f680b49ceb0adc15883988e7b39d439e4e918ad21d1623284928e071d142c687030fa13a2e745873c9d1f088412b4e8d8276067a39cc56b0e713a2e40787c49d13127c6924e879cee163210cc58303d2045410c4e7383ce39ca742c2210c12095a388c7f50e2139c60f38e708fc71fd43f14e838d421aaa740c569092539fe3ff87809cfb182412a4e7b8fc61fd43c147b5901e1ed273cc7330f8d1d76402875c9cef38e43e34e75901e20023dcc6fd0f7139ce2b68e7187560802737c7870f861d3271ac56d1c6939b63b687fb0e6939ae3c087ff0fb539a61cf86e09ccf18bc32c46278b521b12312c6250b52189a687cd0f1a8a1b4c6a54e658e02202a3f7c5ff0d891bfe37f87ee9cc70e847264e61873a1b8272fc0e10401397611182250731396e30986828e6720143994e598286085a3b5c8050ed5395e1f083e30acd39562898e53898e1352728c4c709d51fb63f686849c9f190c1474e4d8c861b8a725c2e51c9309dc1d6839883e307840f84e47875e056c0ff4e45840207f41d781669c8707a40c582169c8317841fc4e3f8e8e1d3e3fe874e8fa71bb43e985a68ed31fc43b44765901e1d9271ec13b004938ee0f482188fdb1fb471cc805100538de407873c9c6b079c072873987620802380c7010e7138ce0928e318e66201438e41ff83ce07fa717c4670921) (q (ReplayFast.packedGroup 6 0x3f6c01e892919c90b16034808b1d823f6c021800d19ca39f40e581a1034a0f0c1628e3a9fdf1bac3bf408b81163f560348fdb001a3cba045cfd519ca3f6c0068043007a022c494c1cb012624a47eecc9b023a317a494c9271c9624a42878ce69fab3f6c00680691e5e3e7c0e481cb1af33f546bc408b80d236047ee8f9f1e2a3cbc0e481cb1ae2022c6c64fed9cd63faa7eecfdd1b0a10b46be4d81886e10ac6c04feb8b9218627f4c60108253f9e20985a91efd3f6e7ed8069013e072466f4fe599d2339c3668cf09fc733a421b8ce69af335c46bc86cd1ae53f867a08f549fbf11dc7594fdd8842105c6c04fdb80d2027c79581c31faa3b0425285f71fb618843468cf29fb732c467385d71fb3133c6704f779eee388a7ebcce90d9e33c27eacce70da633a27e5c13b1e5d3f262aa855d09453f06673841f19c53e7606480249f0f0f0c7bec57d1c753c7678e8d83084236327bbc7950eaa09227b4c68d0c493d46757857b1f893d0e2528f3985763cd630182529cfb39f46c184171afd39f6215841f1af9022e6b28261011532ae2bd86b4811732ac6c68d651b26017473e808a9e5f06840d283c31e4b160c71d4e7d8bd601743a987931cfa360c21084029e3b10dc20f8d849e2b18242094ec18bf6104a751c0f70ddd392e757857b1c9539f67cf86cf1b25050e72b81429cbf01bc7924e4f80ae3c72407c5ff1cf920162f68f508fff01947be47fd87463c523fdc62f1d811fde1d18e4e8feb01c47e547f3807a3f223f8c0671f811fae0e98f428fc317dc7ce47d780c23dda3eac5d31ed11f3e0968f388f9b0f7479a47c380ca3cba3e0c0651f0d1efe10d8ea2840f078c103420d83c608323bec56d1cbd08d610d8234845f086c1174233843608ca0f9c1e103e507d60f081f4841f078c107420b83c6082a104c1e30411093610e824c848f0874123440587ae1012124c21d04911cee3be873a8e431df439047778f9e1dda09cc7cf02711ec63e787cc8f431f3c3d8477b8f9e1e8237cc77b0df11c2e3bd870a8def1f0c37b47938f861e4a389c7c30e251e7e3f8879e8f331fc43cc47598fe21d6238fc7f10e3d1db63fd876c8eeb20143ba46f5900a1bd23cdc8050f3518b6407862c8ef3203c3bc47bd8fd61fda3d3c7f50f4d1c3e3ff870e8dd71ff4375469f8fe61a7a316c7e10c59169e3eb85a68f771f542d345498f7e15223bcc7bb0a911dde3e085488eeb1ef42a4437d8ef20df23b9c77506f91c8e3bb837c8deb1dcc1be41398e4604e2003c6f5000d1bce37980068dd71bac00346f78dee001a37cc6f9000d3cde2ed8f369ed7017c7b54f4583a63d12791c0771e450c960ea83249eab01947aa435387be0d4a787c21f1e1d08c62e782309dbb0f8c76e4e2380ca388a755c2671d5533de1ee8cf686930f741a442bf80e20afa39cc1e70e7105160f581448503088c14042538442094a128c22104a107ee0f381fa83fb079c0fe420383ce080a120c21f048108fe10f823e8477087c11d423d843e08f2127c221049d0fd61ee83f487f70f741fd46378db618da209c3df08250bbe11282ee899b0f8c2664239843e08e210ac1e90429084e0f482129fa70e9437043f787ba0fda7cfc6051f3d3a7e03a8e9e9ee301c47b84e8580f23a1274cc3dd1d313f461c7838906993f3e01285b704a53a860978ea09f9b060c0124fcb825e02727e4c1310131040608080249f8f01ac11082b904a53f162a784a69f8717842844fc1825e02627dfc12f1e913ef622583df09ea0d4a76cc54b1c97153c25142c58afa14fa160c3c11c95095603582211db2180c16082c504a93eee17881669ec301ac7b047558ef61d52185c26106153ee605380fa84ab095419bc33707313ede23284969f6b17fc3614ed39da618627d9c04308a23caa702c5e91c093cee79d86189f631574285433f84420cfc30382509f5f160c7d6c46509413eae110825504a60cdc73a46618ada19827b0c2211ec13e8e3e387ab900a1eaa756c3d71f45050e75685670286133273ecf3d0d850c3611080790c1239f412983371cea0c34357424b843a092a185c21d0bd60c2a7a8c21d1ed60aa47a8478b8bd21e2a7d4c5e908053e9e01581b701113e9608780249f4713842024f97839a14f27b0c6071ec11f7e38587df0c3113f60e78f9689f713f427d4f2180ee3c827d0c49d0acd3e7e1ef807709fe104a7cec68f0c4112a634784a5894a155c2544f9b840a068238ac7fd0e293e660e88f97807e027a7a9c5d71ea50fe61ee804907f13e5605280fc8ee3203c3b8837c9ec717ec7b14f938af616527c8c6a10d853e3e7bc8f6a9f1b3e240424f7d89c23df27c5c5d30c5e1a1c32d45a18b42100a7c4c70b0ef61e54200c3d708013df61eb825f0bea3df47c3c32d1ea93d360328f4d1ea93e161108e7c9f07070c04f4f81807e02627a6cf4d0ea93dfe1ee83f89efb3d042024f7b88063de607e87190f1d1e062ae85570a010cbe3c087ff00ca0cba392c7fd0e493dde2d185a106170cb4125430386160c0c1cc4f7588ca129a045c21d01153dce315864a842f085c77e4f218bf60f7c2248f209ee30ae474e4f6f8b6e16e40124f2f87ae0ccc7978f551e833d043c94f6d891a12242b34f638bae3d8a27dc4fb0acd3dae2f684029ed31a5430f434786860d1c1cc4f67844209527b2c5fb088a) (ReplayFast.packedGroup 6 0xe001800519ca09543c884a919de33cc2ea8f568953017c20a8f6119e217c4201878d1cfe01ac67484a919ce11440ea8ce101fa1fcc62f479184aa0ff4001800519be1e4422a8ce70da22ada3c8ccdf19d21b3c678880519dd1bb62ad856509450f367a38f6a861716cc32b425580060014376879106162da45b588671b1612941e6825490cf35bc3678d891b0e20163038f908fd718cc38bc0ab05011bb6376871719c51e463c88d8508aa360a3c8c44b089a3632185c30b000912a62548ce88e2f00142268ce88ddb000c30584a99ff21b347b08cf08617112c6734135877e3c9207fc5f70ba61a1c30f408b8ada29f2001cc9b000a000c22a8ce712de0014001844d09522adc3688d77094a175475f4003800a1e44001808b01fe33746738ce9000a114420a8ce51c461e543aa878d00be0f5c09a81191fba338466186ed007a1fcc185801519be1fac6774135800a114420a8ce51c461e3473f8ce101fa04d40988c5e826b001420a8e230f1a114467083d7026a337c38b803f01323d14677471799ca1bb673f9005196200e4759846f08ea32f20b7c4751d6504d61308f4d06c2234a07fccdd00be105471187950eaa339c0ea88ab19d1022e002808b0896338a045c79119cd000e3c88005082a3394034808b0fe63f7438b805f02de000c6b386ed18ed000e00283e500be33941eb80690fe63f7420a821d0bea388c3c6878f0f2a39fc38c875518ba04d449380fb01fe000c1548eb3190611d46408c870ff632120b7c16f1aca11446b0416f80be0ff41eb80690fe6105410e85f51c461e343c787950e321d5462e816f08a231e409a8fb882df05bc55c8ff68e2f1c5c6b1844b1ac91c5e38b808b00d2087402e8805089631ec6c2480580ba08746c6892718f91c5e38b844b10d11c5e6c184471afd022e20a81cb039236346b28ff71ae217ac02e86cf1b22364c0458d8f100a0aa433d8d830492111c3a787171afd1e466608867000a14341f2845719d21b34678879119dd33061fe8ce90d9a2ade55b84a490cf338400284471b0a1b344338d88997f1a3c75f4cbd99d631fe1508cb298b7174c30f41359cfe017410e82050342068c7838135064e093407b86ef18fe31e401c8c5a98ff03f40188cbc98f7249c63d4ab980d207243f98c7d014e03ec10281a11e0e04d455c8cbe98bb01a43f98c7f014e03ec10281a11e0e04d46608ab980621be255bccf1011633ba19cc339034927de030830a92df0f44679492787aa029c07e80350efe1c5437580fb026a3e6a455ccdf0616330a434c4511af9219e6c3808b09491e463028f908e2f1f647f5453f880619ec79d44c38fb2060675c8e2282e315a4248416f9b06359463e805d014e04747118f4d0f1e0c9c38c81a3040a03ea002c00500d63c547a140fd806a3f7a045c6a11f6900160028ff11eb9001664d8cdd19ca022c4938ab701fa028408c817102de04c467184c300b6388c3c787910e321ca429f80fb01fe00140538245030214f462e453f956e3394711878f0f4e33a40ba8c5f094a184c2608ab908f21a2c67544c392de13846748cdd19ce388c3c7853f0f4e184c2c284c282e3022c66140fd956e249c0458ce500da3fa4050809f0232009c021803d007e03f20b7cfc11fce3f5a07ec2151986016c07e816f13ee21a40b88867014e317a0b7c05b19d233740b7817518be338410e88ab014e3f6207ec05b1062337462f8ced200a029c154871701f93f5e4a58a2f02ea27427e0c94b145e05dc51346f38de603f273ec0430bae0fda55bc9270a7a2ada66cc5570b35335e2d48ec6956f33947e0806d1d823f8a493c9271cfa336466b808b156e3d767ae84a4956f00f455b813119b52ade0ea900094fb0eac0ff4927993639f466c8cd7011604c467284a51c9608544938fd701ea400c53e8ab70ce212fc55c4fe78786084a7ebd00313ed39f603683531d8239f40ea8fd719bd3f9605680e89fab0b9c0a24e7d80da3b041a98fe499b3339466c8e7c9e3b1a3430e4cdb80d6027266cccdb19b2335c01e83f50d6a15ec29c4cdb99b2335c01e8ce51faa3c7266cccd7007a3f9a66bcce501163ff466d81d51cfa335c66c84a50bee3c9c6774cd998be33947fe8cdb0116075473e8cd719c211dc66c4fd99fde3f7a66ccce51fba129476c8745124a023c66f8ce9145a3ce41308cdc99af01b41a98ec11e2a0d4466b8cdf19d2336466e486781f6219c3794e7d9cfa338c20b8ce09cfb01b47608ce1085a33a2379c7190de536062ab859699b7336c80385d519dd1bb601a8fdf0bd21bb26bcc06b1e71336e6bc81cf19ca3f7466d8ffd1b02022c252892719be023c79c8fff19b935e67fe8e7c99b73ff41a98d7899b30cb41308a2699af336466b86cf19b535e673e81cf1af139f66738fd91961360673e806d1d8236046bf842d1b19401e7f887e098bb31742708c7ca00b017410e8cb118be330c09b8031014e1bba493c9272007338c67384e119853ff67fa8ffca003337466f8fff9ffe0cb46614fff9ffe09846744fff9e9a338a7fec0431db23dfc1fa8ffb8bba3eda7fccce90da6337a7fbcd711b1a09846b24ff580863f9e0368fe69fe71a643124ff180da3b027edc5f709493f562eb8f7e8fc31f84252492988d202d210ac5830429168623b83e8858b16841f4408b9faa0b14034808b1d82))) (q (ReplayFast.packedGroup 6 0x1a5c5ae50d3874a1b8a6c2c0791b09434621d85cb04d21f7a792c4231e4918862e986208fff109c3ff50cf8366138420250cd8b5e16c4012490d87be1282474c92511d2030c48650cb91c2240c06188fc8ddf052437750c98bfa187a120c04b04813dee02f8f7a86330c640b450c78c5e3b82862c25f037602227b7c1eb03da3dba861c5b30cbd43060f5838b072207a40d081a9039a0d32853c575214d42fe27a834e841305d410442c18c1201e416050bd862208ea85dc0c303e5194632686510b8918c636d86310acd42e61f6845e8337065c0cd802484830c6412050b787ba0f8424850b580fe04a20cec3c30b02067475246b18b6a16a435850b38786062c109418d8b02063475250b18786066410950ab88ca42ac24850afa14a39e42c550ada14a39e42c647d18b1e0494390c7210fa142ae2f08f5d1efe42a60708202a14f0834745ce8b0b153ec62bf8fb1095542961d080bb03e5405e27884a28a2b131c28a84d49d4f405c75350a39d7a0c6a850c76d20f909062f18240a13f15fc20784aaa0f30ebc83c509d80e6104a84dce391fa541ae2b58e468dbf0e8c32186df100e20243b6876120d54266373859ca0af415c14550978c0e094284ac2730ff9424e1de82daa12308a41b2861307a235ca847c40f0d69423682d8a7ea11700fc04e5089874e0dc41e9508780e2093a842c2730c8a420e061828ea1033e7c78a834ca0ff131c828d051100d0bee3b682faa0fb0e6c114836505fd41ee23680b4a0f3056c0fd50778bbe08f279ec5b51e7941d62b58eaea0d302dc83450738ee21d6c14650718bbe08ea837c245055541b62b58cb4a0d708a4146837b05f541a60a381faa0cf0eac1e9506584e6200440487650ec21bfc156828d04ba19fa831c7630e0207d2830c5210b0d417e06d8e72a0bb148426a505b84e60a3a82cc4650921415e3b6875ea0a31eb426a465388da4142327c6530c9e171282ac80d1fa5414e09780b481ab15a42cb40cb81aa032c0125051820a02d2827c557092d11c623884d0a04317747bf477b8daa4084370447d8ef611f2826c56b0e7207fc02280cf02a60092824c39f2091412e3018250a02b0ec480a47b38e761eca80ac56b2029412617e876d100e1b82823c6130d0941163f686dca087056c18f50418af214cc2cc503f8a663aba81ec533081e0644283503b899a07e281cc56b206940de40587b10b0d40d63738cb4a06715f472150318c86398c817cf13051940b628b858ea057151424050298f5a1342813c56b14f9409616f8770a04705440fa50218dfa201a80fc79f0e6d1dee3bd880aa03b178c11d501b900e406637e86d6a02f20243cf8480a02b03641005013809608e2808c6491929403e2ec823aa01b15ac738500b8ad60802804c3bb06de0f4a202c057084e17d40448ecf0809401e0e18f06a00b1764801c04104793fc62268ff0a00306d46be87490001050e2a6814283f301140b481e703f2159a71ec06f1c791ea62fa82488e471de43d484d6858f01c416344998b9600b438387051d2e1d3c3df823309320e6c13982ae84af022412b8000855f17ac02b849904960b7c1da82af0ed21c8a7fec4b71ff93d663ee86189d47113c7bf47bd82323b42392c0710f7916962ec8cbe865b01147ac81691cba3e72123c047047905f638287250e9e1c1c10e8d71065a04dc2d282471d4605f27ffc3c907313ff619783e89ff311243124f4580963d12433c5d110cd3fde2c08e3a9fdf002411f4f59808a3d62160c5e5009e0b027f6c04b0bc60c6411f44e78f6e139a246c48d1fcf01241fa4fe388863dfa7efc5e5009e0fea7ecc28107313f5e31982809f8300bc0444fbb89ee110c78a47df8052179c090867b0fbe021a7dcc5e5009e3dfa278c4f109da159a7d0c2a909313e6e0dd80008a7f179c29f4f61809e32f27aec04d1c813d5e2228f7e9e9b126c7d04f458bb23d0e187823e9e77175430e4f358ba20fa22d0c5d10b413c962f6802902423b4278ec5fb0c413b7e172834e9d6717bc1244ead83021c12513c5d7089e188a1a8c351065a289a747c0791f55364e2f78057023e0aa40438edf049136462fd8d8f8892188a6c5c075197936266c38fab0b5208fc11e8301052639d41cc833b049d361e14b83090471361630482529b070a4c1cc470d80a63dac76780848dd71bac38680c69aff0fa473586189afb00e417b82329ae30184196824a9adf178c11f4b6996d21f6a6b1c2e507820d3a6b0c187028933b6020806b197933ae2ec823c99c7175c2844ce18aaa165a117c22f198706043a344c389861862660c5f71e3932f62fe85d905833d9c129823f058208f2643c5e5047d32162f2823c990735e42524c8180860fd263ec299047931ee03481c9013131e6020823898ef15fc7ba4c5d9d2e0d6c1194b6b80d602625b4ce9704652ae6036844d01392ade2c18ea4924f010c229809c9157056c1d7856d03fd21a601d85cb0c321f6c73f8e9707d23adc23782831e51219e01d8fbb046512662f582630491125624a854f093120163a284650a961282163c2c70c063a3a080c13b02023c1a3dec2c71e691e967f680fc82fb04dc0d7817c8f47018c75647858f7a1e12001c00319350b1601a847705891e463b087228953162c3ba87c6858b13043d287a31cfe3ae4162425585ca0c6a002c60704a5) (q (ReplayFast.packedGroup 6 0xf4a8eac6030ce546d62fc91b50d894666605919919a9474e1d290f8a39b10242524a87950e0f1c8e651d188ca45728e6ca8707762abc51f83c92399473e1228d02a28b03d48a251cd86be344a8e5c551223d2a1e1648a86a3930b941a551c78b064716752806f1c750eb61d6815f01be07ea8e1c099238200fc0fd421383d2085c10951c1807a02628d8c46509554576203857f09412a1e8d88a8705aa0dac1e88251049e421c2fe8075042632a46a78a3f0c2645728c8d19118452a1e8d8836b147e46c41e88b5d07a20b546818b5f1b0633cc12e825b1a9e302c3128453089a34f46918d2f0ba200ec7fe8a87048a2ab28dfc60700e2094a8dec067013a002c08b51bb899a159a718d1171c62048a8dcd1b904ca097c66e51b997ee09645fa51b7a36e098412f8c02a36f33f41358bf6a36b16b430f51b3860a0e628d8c2d5075a46be37483d2a35b09148cd51a785ca44060c591a7220146ae6d38c2304ca35b28c3c5831d4a461c71d51a984ce33728d3c34f0c0e094c0388212a34b09141ae8c1aa347463c78551a180d206928cfc00d034946760358f66a3370d7c67a51999e3e31ea297c0810a5e07028c9d04b2325465e03a8fb0a2b703948ad51959f92140a8c9ce85210e12928c8cc1904ba31528c7c2e702760c6a8c6cf0b1c75462e2bf8f14a313191469a518783063c2a8c2c4b71581460e2038458a303101c252517f8a72077a8aac22522a945f67329116a09f152c827517b8db609ec1cc4fcd83123f328bcc067013945de3218273051945768ae8a86a2a303948a84f0b82223c2a7d2c3b90419044e0898fa4a2eb0e9482a81f08ef714a43bd50a982be42a28b7c35d22dd45ce113831aa2e303d41dc9130a2df091467a516d8ec21cda8b5cefd00121b2a8b4c6ab0639459e03a82528acb07b42b284a1094e102c08b51658d560c7a8b1ce7b0c9545860ab815f0049457e2f186aaa2bb03d4502515b8ada3eda8acc38f07060c728abcea51cb20692530c31d063e012c11e46378c862982235c46b0c6d45561738024a2a7429482ac73b20a945462b6820288d3055c012446788ce11a414050dd8aa6159486e8496a29f34cc672825d19f145260ff9149040145360238ceaa29701c47b35149808a03aa8a3c20103fe01143655145848a32728a1c2e9073145061ee83df08ad44fe2d685a90d910c8e17483228e971f8c3a5490d87c2243289ec09908b519a63f386689b070eb41808d82a277006c0d251398d56356a89bc06b049d44d60578280a2670c041cc51318aee0832897c3c3073131f60238c7ca25b05ec895c577041544a632084b70fda448a893ce390dc144962ae8490a247190437151219cc63994852466d8cda19bc2e2511f875e07fa878c57f094d05f6203850680c301840be4ffd897a3ff20a1c55d028540c61d290309c0b105c70247df88761f7a162c41705893d062fa8f40a1af108487850c58bd6435a821c05721893a3e3048e8e9f1f017c7c7453f884214fa3d2c42d0f49198600586609ff711947fd4e518ae63942660c5d71981100e02c8402841315dc10446df86ca1b7a7d0c3af2085095e01482568b43015c7d044f38066168219cc1410671079602484f28273079409c511d874242ea88dc57b1ee944662bd910ca22f0e940f950bd8ad23eda79ac03b1e692df62ff8b7c8f5301943d450078bc642f27f1c069200d3eee0268fe29efb01dc7dd47cf808a1f3a6e7c3bf1ef937166e786cf0d9a37123bec1e70ef943d62f090f4990b013c6424e7d88a639f278ac0791e293c3e0278f0e831b0efc0c6511589661632889c14d22230e940f84ffb9ff6124a826c3b12099036606c9078a21f15cc2c5510d8ad216520b5c16b0415442e2bb8175041544262be91078dce166a882c5832207042471d4e518a1e3942880c18b07860d2a87fc5d9054943de87b84a6a1fb15b410050fb8e06083287cc0bd03e543de77e80730941122e243848b0acd219e74b8866a1eb01341fd50f380d204ec0e181a49e831e8c7a08d709ebf176c7af4ed380ee3e7c76950f180ca14fa860c0771da713dc86042499da609225a1cb371686106459d4e6f8ba239ba7bbc0651eed39be01d8e6ea1db00ec79a846f1ebd43ae01d85d11d6d3bb600c8eec9cdf0fa47378eb69e5b239c0da8f2d0e993dde2fa8f76a0031a4c79b4d7d8ba24002473c5d11af9236687588d9029a239a875c151029e2342247c5dd0092123c1fd4e878b920fa25bec62f0d1219ca5b6ce870dc52d9673b86e28547011c1514b618096438a575c04f21c52b862da86aa95bb2b745b08b6495bb2b848768aea95b72b7456d8aea96cb2e3c1348b6496c309ac8754add95ba2df412d8b6c95bb098c1348b6095b72b7412e8adaa1df17741f950ed84ce09ac56d50eb95d609945b650e98326076a310c6950bfa1882873c1c301310a8e2ef82a304791f562fe87d4a1cb01048714f1d8d2a174c78e50cd83d607b486650e3853641da870c77f054e1d3c12450df909202ec43f47498e923aaa71fce3f1d6d100e20e8402998311146604ed78ba200ec76b8eb68ab715942ad81ed03d2045c15e84a0a1bb15940f3855303da03b407380490921436e07984a2800309ac0d88000a197096c04349919322432a86cc5ef0cf610b412e87a49323283405d8990a1af171c1318618a1ab) (ReplayFast.packedGroup 6 0x33ec6a08d3f2402349a93ec0d7004935861738d60a18716a486151d9a3b2337a8a7d27d229e048490c527f8016002408b527d932202f405f898c9b3b077c0ee81550351322e39981f2984b37046128d9d04c6322a6f7cdef1c0610a462151339a7e30043ef826319f53a2e87a831c9b5f13c429c4d8d993e341c08e8c6297c736345f18c6702362ffa5f1c11d023e2f8a6cfc06d008202726c6cca318b204845f54d738aea3a2c1054d5f861244ca609cc8524d2117a606cc131ace357c12e82691819359e609826b04c230326afcc0f04c6357a609cc131ace09641328c0c9acf367c12d8c26982735cc6b3825f182535960ae81551e15307625d84ad120530466c68c1104ba09a460e4c119822098c6b24d8d9b1a313412d8daea4f714b4295894a98d3178435547cd8f9a0c723efcc691a7e34c46a18cfb1a8230042e380570fbd472620985b5099945a60378071239144d62da85a90d5536de10f82251b6d43f632a915a8fa312d43e84dc381b643f26dbc5c30b6245a26dac3af03ce16ec89a9142991736746e18c8b1b6e37046da85ef0f4949e61dc90a6a4eb12d4516455d8aba12aa939c31f0d424592902c7b10b1d45969029164a277004c89d4ea78c920e8c753525d802a00240b450bb87864412839c0c30c8a42ea7ebc1750a3a0ee493a4d998772442a1ceca9f073a28fc1d592511272417c1698a6f24e208a431b865d1b310e761ce8a9e855b09cc156439da4ba49cc881925705a60b347eb8ad1147e27345378a89155e0e74114827305be190c839525d953e49741b28a3ea4bf32148388e450929497692e925e9e073afc2fb8f02a4ef14740ba9275a416442a881c583077e440a939d251127149c6722901303f549be1a18e74a47b178c3564f2d805e3cb2776d23d1dda17120cfd267033d49b60ac81faa4d70724752526980820262933c01b002a045a932c12118e9498e12c8ce49ddb3bb400f8116a4b7127c22b5023873a408a92bc1e103c6262217ac56d02b2495a179c19100ce07720fac1e105e60bd40fa515187624542928d26324a22b444b58a9f147e0e7c309912924b5498e5378ad1147e25ac36f8a9ea4bf059492f8cbaa4c30efc55b525f829e05444a05093a1260f4a92ec36f1a25496e71a8ac6a4b303cc878525781c207f28eecf0b23ba0092353c6050d4d2b163578d5a8a2b053c28a46f584e60e6c37a4a6d9cce18bc923463794da190431b4a6d958a29b28c6c58303ce39742b6877d08ca39648c6473b873a1cec87c52558bbe195a7adcf5b22e148f600e8017022d4836333860d0d050dee35d85130da90aae1bd82dd241a0aaa19ac359066940961da90248d530e9491e42ef8d52132c17742ed85da0d327e2c54b1f89494e00d800d01d141260a79048a4a327344b5924fa4962a7a926c40708b9492e9208e651cd1492601e80e8a48f16a4339524585d60d3a727c4270bea393a921c2fb0ee5479623282bb094d478635086c48f2317ec2e242f585ee0bd43c8828a85e70e6c17950bba0b645b485d476d8eda1dca7ebd1e515111cde8f0873485870b0c7eb42f38e621cdc3b8876106f60bcc1454e618bb208fa406c2b11fa11cf639e8e688e771cec4068e60a4830e740a881f0a47f05448244161807e058291ed1d31cca448a896c3b72259321e0278c86a47702dc24a5239801a005404c5237808e35ba8ecd1d91a1548d60238045063548ce6988c01023e3292918c0ed18e948be35d8acca33f489c8cf80eaa45b00240b1522b863e012c18e5227802600240755199803e00440734e31807a336a4b5ce31043225aa543c3af150d2ab690f804106352a1e0ad824720f125ae1d3896b06d638c41e0922692e314a4292897092d748ac1aa8a8706e248b48cc8a57155a28a44b583a32443184c91086e0a33348ac1b8922d0dd2281c51f811912fe05cc03f9198a45b0b3c718522b9c6248a61d383bd244f0f4c912c2cf0dd1488e3388f749847098461152218a52406a562c64915894656203857f232947b632191eca0f709f483d521f8636481411e521d8bbe196290dc5b30cb1450e36c9142a0ab415488b521998062fdc12e8bf4a42f153c2369148a42b302c909c1211a793f5e0578fd6a15315b41d790a8a4231ccc852520f8996159a8c6c5831cae46328d8c57f23614836121834aa4171d048f0c72f037911a61d781e70ada22ac3be866108d13ad618f92051d6911a6234911e9c632a2471882730ffa0e8c8f08ac7147e1b842b688ab100e447c4bf872f028e14a48fc4247a40a091c18d520986620aaa903c8010dc1481618d85e3063d480e1e1834ca25f0b9489752018b8e435a8ffc31d0bbe29828fec3a30dc13e867d08387211147b61d1828f0dcb1d8440486e488cf119c1cc476982460a2c3b491eca3f745b4147419f80de067a8fcc36900fe07028fbc273051547d60338098a3e7012478651f198c6327c77e80091e1947be23a8f34a3db096c15551eb877e38ea8f4c14d22e906fe1b481bea3cf361425251e5876a2aba8f1c5831c8513ae35d84c70a2605ec27546f18de202228f0ce3122a62732718ca8714dd307e05d8e3098370ee45034c0d983630341338c1ea36f46dc5fc8cf504c6342a8efc7ab09a905ae35d84c70aee05aa778cefd00123bc28eec1890429476e0a681f0a3b3097467a51d7877e)))) (q (q (ReplayFast.packedGroup 6 0x3e1485f8f149f8301540d88fc0a5474a8c5cb52b9805e05ba95bcf8901114ad627c92b2a2bf1b648af52b38db2181c36152b1a47a2e12957d23d15e513d630284f50d854ab621a8b9ca47b1b64188923ca43b1a2c90e4fa79d5a3e9a955c42f17593f867f08cf48f231b6c36c83df0f214aa602382990d9704b436552a78db6158c1cb85590aa22ea45cd92a587be1a9a951c6d3178d0c6636c86aa809f013c18c52a180520484043529f88f60fa290ec6db0536487294ec4151f713f0621a8fc0a5334a645cf842d17714a6e5ee86cf172d4a662188437173917962f28508a52f2f045c5c6cf17154a565d48be18d9e2e225cccb990d9e2f82949d293084210b45cd5293975a106c5ce4e5f889613dc0e58e5e96db12cc3208b6ca523190c3248930a51f0eac0fd528d8cf218ac144864a849317ac1245287a43209a41318cdca50b15a465a527b897e03d487d52758746190c5b650fb8aea43ea91bc57d077e3a928d5c311246d3d0612c8f409f0701a401f8f8287170e441c5834a983346ac12f82591831432e01690caa29b0a646424ee98532453267ac5f51dd124ae66f8cf504b62fe2256d275125612b44985275897612d45595233a4ba422a492c4b9097e2492916c0152459485e296858ea39b05cc1db8d72a39715ac10150618b0e11ce73b8fd286ef1484263857320c21f143e387ab1c72134437086dd06ee11cc3bc51bb8d021bfc3e551a38ae6145c2c55051a0a239a28bfc0711d3913ae2bb84ea9f430dc47d04e31826238c28acc3ab23ad41ee2ea90c8821f043c83d42af84c60aba24cc26309311bbe1ea86eea1db176c87650178afe405a080c06f0201420603b9080a29f079c18791cb1abd452e799845b0a8144ce27b8f1a986730cc2168c4ca25f0c747ae831aa1730e840f94fcf8aea276206bc0d71efd36be1108fce88d70554235411185b2044213fc5750ae6280a088c1110d221f347e284a50d321a5c13f858505aa0f441678f330b0a391c85c846520b243742218daea17303b46c291b717c62422855c0f524f1428e2ba88fa9ccb39947544fa580ea3c1a6cec0f51f49350e8e989a284ff0b5413f47cd8ab2158c253449d8afe140a236d0f522b109fe3488699093a0f440ef815502ba07746a18111094a0f7c03b83a71b6e00940f6846d094e43c42ac8d9d05ca0eec16783992102361413f91cd08be3f4464287cc8abb15542ae4f1b80ee104a762c0130012039a24ec69109393af69138200893b148424e4c138a5a14ac4b9449d87a2044417884a50d32127425282cf1b0a48cc69f8c011a6246dc21d8900893b1a5c33a82cf1b0a102c609852109391f7e3308c330fbe313275ac5a9082537561d081f09acf485c2514d61a09642c41294d438b0604448f54ce788f6319a088c691022130962ac85630941307621a8dda982307a4897449d982212723e8cfb905321252088c2d502210fbe1f787d08cc319846f1841d1bed1f7e20d8c3c8cc310a421a8dd48acb177c32f449d9a62300469f843b0ac911ae2658d6087df12ec25a8ab4822316141f7811106e20e9c6db849d01e61a6416787df236e1484235449d86e206348bf8583121a3592088c1110d321a5c1e883ef0cea0e9c16783c90fbe12748db927a893b0bc424e86608fbf3c6c67346618b0a15048998f0d008e30449438d310976159224ed0dd08ca16142a090a90cc215b48558db5250642dc9428ce71f7201cc6088d4282231a6434b83d107de19d41d382cf079214842c28541093a3bd48a380ed022249fc93381631d7a16b467391328223127477a914701da16142a081111d6a44ca24ecdb719f616142a08d85093a03b4899449d9b0a01cc0f3849d1dfa045c612820103f61f7c0578d670aa246ca24ec073093a0f7c0868ea522c23e7c0fd86cb008e30446de8c1d24ea240275ac2530b6a339a67dce9907e633dc2f0832099cf01c412990870b520b943558a6096d3176c762865e95c32b8453049918baa176418e47d1925a12b4499456f8a46250a2b2cd3f1802350467d8ce70b8e43140168b6887df0b541f7446b943249e44ec43ef8d2e11ac77a83ef0aca3c3434c845b074e11742868c8501e63edc1e883fb0b52178418e82e522963034484914f0fa115961f7846b1dea16141d7869908ba080472386cb23a214ea1f7c46b0d32116c1f7804d009e0e9c1e890a288d74a3434c8697080e01cc24e849b07be16141e882cf05aa0e9c1e48db71b0a3ad4786846b08be1254799856f230e045c9338565015e46ec1cc91b716722bf45a7847b132111ae203840900e6127424d8c852172045c2b280af08d6450c77683eb0bc215bc173831ca17312741ef91a31d493ad66c283a7080e127424d858524fe07a475290b91e66110c0e38eb50ade12540238c0d121226648a98a129d6b0b9c75a50b9a172117a946c3af0d321a5c07983d1059e0b546db8d85251a056c455907903be02dc365850d008e30344848c0d0fa31f4451c528d9b0a01cc1ef85851e66148422f8c1318224a2c3ef84690d954a2e1d7815f009207ea75ec23d1d794a268a186aa85cf0b9c8dd50b9801a42e4026804f0ade46ec18d528791c247a446951bb87260ba48dd5285875e455418f831d043e4582941c56d09213af690f8ebd0641428e8518320a50305b46b95201877235ca6a1cd311a86) (q (ReplayFast.packedGroup 6 0x173423a90530f061f8c19986750cf24a645da43338db61b647b98bb50bee1a3c45b85c4861f169459e8b9f061e13041998f4315dd0cce2d2821f16020ccc1ef8b9f0db2087c8af8bc70d9a2f5c5ee92550aca1814327433380822bdc5cf80cb071a0e4c2258fbd0d4e2c347958f8508ee2ca45518b3106662d6a260c30f173e0c667a18bcc861f0c642608b49167201b41878d850f9b3ce43d3c2b90f991a9e036844b1f7a027c79581d5069d16560ea809e861f2d4457b84750cfa2cc410f86d90db60f7c30085c50bc62e7c06585590aa20c3c1308a2d146e112c3488595146a14845e3430f843e1b6436d83df0c0217142f1806d00820c3c225809f03aa2cd2187c30f099e2f1a187c6a71d9a0c3c59246a7971a0c3c59144c186320f7c36d86d9043e2bc430085c50bc62bca18ccaf7019619e418c8aed15ca179c3538ad30f4a03f43c187a709822b545598adf15c70ae46c24ab384c24abc57144c18cf21302353c663173e4aa43e643198cc60c642d485e315661a9c5d34ab380da158c6cf8413025e43c2353c3190bc62acc331863908961a9c34d8bc707a23b32353c3190bc6112c57b84750b522acc33c8663178e2e7c51b84cf164a0c3c5cb8261170a3f1c3e643199566010411e82990b4a087c57f8041047a0a0c2ac83df043e154436d8563072e1a9c2e3806d15ee11d432587e50f0e03f40b78b0f00721b3418c8af908963e62559c04115ee19e431580cb1742173423a8b1f047a31f41418ab316112c7e2f18bd0962f01a48734b1584c6015c1244b078b4a2cf2580cba30bbe2bfe5c492a695ef2efc2d28bad0f222eec1ef86db0ac60e5c2ac8551043e178c353923d252d159636d85649567458c82945a5968243cc2d290f316722acc23a847715ee2e7c7a18691161631f42f18bde95ef2e7c1fe85630ab249545ce8b0a956743cc59c8b9f15ee2acc92a8bcd0b9a032c5d78b7f1e024aa45cc8b0895672bdc8798b9f07fa032c36d86d9070a0e4c57f8ab308ae116c0208f01057a2f3c033812f0ce602642d481d122ca08fa57fd0f315ee2ebc5cf9255160e0ff42b185590cfa2e04131826115de2e4c5e784a295ef2c7c8798b07173e0ff42b1855917723ed486d8af725522bfc131826115a62f3c5804af7872a0e3458a8af704c6098414c8ad5162e3914098914f01d9436e1fe85630ab2436a7dac3fd0ac615645848b9d808e0a6436584a2963f19d48798b3907fa032c2b18559253e1a445dc8b1f179a2dfc2e68b99865e414a58fc5590ac60ff48798bb916724a7407e877f1cfe3ae43ed80cb0db22e1c67a84db163e3ed45cc4b1f967217242f483fd01962c7c5e78b9ca53f2e7c7a1529d80be047416252558db6495294cc5f7252b19cc90ec2bd09453c061fe85631e01130623c811d09813d0e36d85df0536197a5e7c04100ce04bc3f8809d03aa115a583cb0716712ef602f8fa897731c942514b07973e2ef490e8bb90bb22c1a5dccbbd177200e40658bcf0bc62f445df8e6b82de39ac7a14bcf977a2e7c5e78bbb243b11d451c4bcf979e2ef45cf8b0708ea19f451b4b07977a2e7c63e8b0708f628e25e7cbbd0b9a2ee401c80cb0db219d45e785e90c321f6c73f816f25292f3e33a8bbd0b9a2ee401c8b9f07fa032c36c821f177611d4516887b07d2116c3c180410fc608f41418f730cda2f3a5dec6d9243a2ef42ef92958d562efa90ed15f243a2f5c87980ff17a148768af85e9161a1e9433d8bdb243a2f5a586d15f16193d0e2f4867d1fd52c365eb82a316192ee67a18b40861f0e142a8830f039e2ee40b281310401414e01a929e9e873d0c829847708ea3fb45868fed05462f5a879c3fd1849414e5cf8a389e873d0c36c86ab16493d0e2f18b249d9b1b4c5cb4c87864e136c8794bc580b200ac0da8088973b2e7430c4bb980820c3c0e78bb1a472059a5d7c6db057647525cecaf504c62e1a208c04b1e850c6618c8bc6819710540658baf1d3210445d88423083a2e725d8cae9082e2b92208c0cb082a2ebc74c841115ce4aac5cd4baf882a3ee45cfc5630aa2124c15184908bcb3b3457484291759032e06580670ab210442b184a2895715642b184aa819701042088415013e032c1ee85af0b6e08fc20a838507262e7c94992bf1e4e091e5d88ba1082e2eea065c4150082027c1c2839301962ebc9618c8681971054020809d0bca006c04f8411070a0e4c10f8b9f1f3207545dc80cb048e08e25dcc041082a158c1ca809d20a6179602084150726157c10f80250bca2ebe20a8041013a10445cf8c8505ae18945d78bb9175a10945dd4bb9886e107c5d84baf975e2f142108bb8973f2e7c94a8baf082e2ee294ac42b08322eb25cfcb9b173a107c5cf45e59e563e640a24411882a104494e92bb25820104036809f0bca4a640ea8fbd2529179694e85e525754b0e79892bea5831e442f28ba0a57b158c2a88aeb229a125a94ed2bd0f22104494e8ba0a57b104420a843d1f7213d636c8b9f171213d45d44b898d9e2e2491e8ba68c9718ac33b864aa577104494e8ae488230f7c36d86d9043e4af42e28411257a4aec2168431086a1054574821f07be0e541c9855f0082367c11e8bb91e563e640a280250196194a95fcf9903aa0c7a95ed2bb085a178c5df424d8eaa093295dcb490f23087c2ec87909d271b643028e92a17f) (ReplayFast.packedGroup 6 0x1aac709433b909e0f8c46483df07ba116422d850d0d320cea439cc4b04b636b2427c01f05b20eac06e83df1dea452240dc3df01ba0f842508571103614341f1884f119120f62c587c51c6e21cc41e484f909e162a40dc3df07c6232406e85bd0b6e16bc1f085c1094212942c18b2510360b3c7764b2581ba0f7c25283dd025e1162461c0dd07be3092444c695228121ce43982091185037606e83e3119121ee00885af047a33941ee887710f60a24444847b1b5209746ee487b99120974647487790f6192443b40dd81ba2c9445f8011003e1a4416c82d51052224407584b5017e324259dc4b51a792cde2a5850a964b0f841ee8b25250622da592c68b01b92c8e23b847518d921766e88e2d0d9e38aa423c5bd0b5e196241bc5b70b5e0f7c00c801107ba2c8a251cd1719ce34d206ec8cf0b6e16f433983df07c203742bd921c81bb037442388370a1a198c1f083dd119212fc45b92830c7246ec2c740dd908e16dc2de8673106e14341ef83e107ba20a40858ed90946124c2bf857b016e036c06e88c91186224442e910f0742322c3e3484787c6211a453c8a70d76230a423c5b70b7a19cc37488c9059a206c69e433b8676211a126c24d0f292c8e30f913c95ff0e848394aef8a42163a45bc33b10b9213e3e38e39109d20862de85af07ba466432c84949037206c41084b5116d206e259881a924b2bbc1ef83dd1a2e2bfc69244ad895a12cc4924b1f8a720cca58ec53b1a912c6e902880a9633096c6724b0f83ce15b472b4b0d86d60f4a26ad2410f661352584c3e107ba15b406d8492960f0d9466f476d8dd2354a17cc76d05f12c16139903096071aec6d2431f874e0c7a242d1230c8220243cf8484960310746014af9874e0dc4844838705a6487a42ac09703bd0c7e172836b063d211e42a85bd0b5e00441ee801f01de197c4238ea90c92202c6f48c950f6211dc2c74af185ca0dac1dd834a9257447473c858e903712fc40d490d9816096c6814859a37224aa41bcaa3106d213e45f8ea9112120de1999141116120561df8ff686672054427841f06662bdc41b484f87ba0ccc1ef8d14906f0f7c1ee88371bae10dc6e94837884a107c6ee481587be349c20a85b70b5e188c1ee88151bb6106c70148158842105c6f146618cc2109c21e84331bad1b6e20c842518691a9e2188c3e87c70cec2de85af07be0f7441b890d15da0f8c35385690b2615ac32b885508b221643208d1d1a6a11dc25b8c6d102a04ac76c46a7906e2bb42d785c11d5e1b6c3558b5487c71a9c427856b0b7a16dc1ef83e107c615ec2b3929518492bb62d785c1227124362d785c122722bc441b8aed0db60f7c1ee84570d1a2432578c6a7116124362bd890c95db0f7c1f0855916be1a442504ae78af6159a41bc5af0b821aac5a946a787be0f743538aed15ce2d0c59d8417106d2bb61ef8b3d0836105c57b8b4895cf2b9c35383e107c60ccc2c885930acd0cce1ef8af115ee0cca573c6a707be34bc5768419106e3522353c6a707be0f7459c8d231a2a2cdc20f86db1a310cee1ee8ae71a2e0cec5738af715f22bfe20d8d3295f32b9c1ef8d2495ef34f420a85b70b5e1a6430e4af18856105c6934ae786762bbc576869915cd2bbe1ef83dd15de34542108d1a95df105c2168d2895cf2b9c19d4aed87be0f7469184171a5d2b9e20a8adf8b6e16bc30e4ad59cca4472569c3b924f511f623e90d286770cec2d785c10d5634e241bcb3f16821b6c69e46a787ba345a19dc33b0d4d1b6e2c985911cad1a9e2d785c10d560f7468f433b8db622c484d87c70d4e0cec8f488370a6a20f241bc33b0a1a23243e6c7cd0b151a9e19d85370d4e47a441b433b87be0f7422b8ab30b8216bc35583dd15a60cec34c8e2495a71a646f64ab387ba0f7c22b8aa38b6e16bc30f46a78ad21a9a51ac4791a3928b623987a68f9b15cc46147a78a42162a3c8c1930fdd1b6e23b84750c9d1a9e1f083dd216e124c31c80b70c9f45f4869433b899e45d219bc33b066d178e03584fc8b4b014c08f843b010d159602a85648b43172c30c4565805a06c4132808889eb07248d044e387463932270c5cd20a50cce1998d3f1a62108469344df8c2e18444eb44c1898233242718d2c8983138426f8cd286670ccc69984251a490cce21b841f1a510cbe20b832f23dd0c6631792470cad0c3e2278fb88197032c95e8fde81972c1c0658d8500f21f32065c319160e1e441878af701960ccc5d08b7f005e173423a805707d21e2438584c1010e097c5c883d117a513065838791061e2bdc5cf811f02422c6c9548b0886670c641878af7173e032c36d867d0b8e0ccc5bd8263218a2c543ec82a70e9e130423c8b0318fa4aa42d48b190b422e943398691175513065838791061e01f45cf80cb145a117c28684f486672bdc18c867d061e032c95c8e7f0fb64314199826b25622de2199c0cb061e0c6457b867d257239fc3ed90c508ea2e7c51b8feb0bce2e1c3488b8286332c1c1ef86db0db2087c94f831917aa18042e285e317ad0c6694f8b0706322e046c286630f4d0c6694f8af706322e8c23b8b0b160e1e445e6830f005e2e7c06582631b264aa458e4319960e1e445cf8319173e28e41878b9f04d63d0c5c9923d17ad0c3e18785a50f222b9c80282831736176457b8b9f01961b6c2b18559043e3d0c63e8bb3160a))) (q (q (ReplayFast.packedGroup 6 0x87c4158cdf23b20a2468686950cb120ae1b7882a96332c6467c4833a1aa4372415c0bf0232003c00b809907760f2c415807f15b22b5c72e482b816e20ac739883295730eec428c3cb1cb9210e4288845017a221c08c800f002e087c11091b9016e2ae408c800f002e087c11091b9016e0964133884319f9214605f80bb10a204640078017043e08848dc80b716fe2ae666e826119d2210e55c8927108612525bfc00f002e087c11091b9016e0964133828919fa33fc55c8927108703fc402482f90ea02ec421482b905602ec417433585be0cd25bdc0bf017a268a487cdcd0da2387a390d291121e19044894127824e1c842c64b798db630ba5b3d1e912b503a6009800901d12d962bf84070d691cde39b911082d7144c0b54b639a2234243668d0a96a305d428c8d729693042410a4b45896a16325a1c4bb242d2d062ea8e82967b1c840934b2b875615ac8058b2b03fd2ce628c910e965748dc5728dce965315d46ce4b25877e4632590c40709392c7e905820a89ab054426a4b0f885e2082584c33d226d2bde016825b00ae38fc1254aed812a02440124ae99f923c62572c0a9008a004256fc4331f352ace71d837f04012a8e31786010b892a5e69d8ca7023e3022528c4951e1e3392398c7311002292e88b90d3016e18e485e49dd8ad2166a4b1c60305760cdc12849258b92179c33b847b1afd00460088e3c921b00448aa48cf80223592464c01122c1230e00891dc914f00447e64469802211a2336c0110cd92226008918682270044089483d80223c2a40dc011218d205e008904c833700440cd465180221942196c01106590406008810084f3004413c47cd80223b822e2c0110b89009600880248df710bc8f746cb8bd6015c132802d0d96092c37d836101111bee2e58c5d0e0d1b2e02b85cb04ca00b43a887531d2e1c2411983670111197e15086ca8933015c24c881a8bcb047c76844ab809632f21a6c5f500ca3ff470285a0848f205c32f88890956230c43d80cb0ac60e142ac838d0726091c2f28f9f22660d342d48601094e397c3e68fbb06361bec41e8a248bcb091c1c6839306963a4c2f286fb114e23242168b8a91931bec5f045e5848e0e341c9834b1d264a6a24bd021092d091e1c985e50c16091c7988043071a3cac1a5929b0db2335c36248c3902e197c255887b146522fe60f8a489163018c29f44ab917e205c44488b1071a0e4c461806b1af2001425581cb1d41230e40b88c91186197c44488cf107a243495a929a921b032c1c983850636075c594896315b206b459048cf81960e4c1c2831b1162182c36c86ad0df6233a464c8c3102e197c44488b10c16032c36c8385072620a4464831d1eba1aac467c5db1e2e032c59e8b2b15b22ce45a08b4f005a39aa464c6af16a9230e40b865f1186222245fc817117e2222461c8b1167a10845a048bf91620aec15c84aa916f131c82848b187260e343049133217d229e5d4842d17810016002834f049d224609d81c3007e219a43dc0cb112221ec5b348918196099c1308b629113197c40b8b450da62cd243dc26704ba2de243bc0cb172e2dd412c8b84909f213c525864114a1213e3248643152d211e0dd8e4e907b032c7658b74906f0e8c4ee482980d63e62410c4f31daa4a8240dc05721950926154805d0491197e32f8b48902f0f445af47cd8f9a10ec2168ae48f9b4ab4574479d82623d2237dc6d918d1091e9498246892f125c1fa46a18d1229b2349c0cb1655197e7f98b5e813700fc03481c30135196e2d486c28b8304fc72c837f03fd0e0e1c78383063516f60538f8e819b0044066927c8b6f00440698f9c85db1a8417645af8f5a1e721f1c2651e59004600883e30dd22bb21f0c07f024d03be1dd80ee87bf0dac70343dd9a0235541548ca680230b54008433b8e661f1c90b43338742476a077c36b1dbd03768c8825b04d236ca00fc90d19e5006690887c680230064008905f116d0046008801f003216dc2d783df07ba0374410856d075607fc55981d10c3e116a06ec0dd07ba00641ef80ef23322012077c01f00220f8c464801907c20f742b683ab2506391c0ff85af0b821acc1ef83dd0a42356c6a2869303a2116a008c89101ba0f7c77a83dd0032416431c83e1003e457400883e31192233c444850d07462d943e6401180320f8c4648011097e03bc584882881df006433a8333003e208406e83df07ba0cec077845886770f841f188c901ba0f7c28684a122ba3ebc252857101e620f2008c675003e20dc00c86750666007c20a846f01ba16bc1ef801107ba345c6928d37067608f4672433b9e6a1dfc75c8f6b025a328a00fc8b1003e2b7c492433387ba211c24a401f85b2007a077c12b0949007e077801901ba0f7c00883dd003e039c40240ef8032230c587857107c20f749418639161222c4199850d07c6232407784bb15ee2492077c81707461bec37140238a5a162a00cc3e300320f8406e83df094215fc58f88b0803300641ee83df0046116c2de85af0cb6206c008801f01de04c407540ef917e0f7425140239546006616c881b0b7a16bc00c865f0676008c22a900519ca03bc16786991d3a38546d68dbf04b221da077c019002202642db85af07be170463d836f06e21b143568507114e385a011c5bd0b5e197c008801f109e03bc40d8023003217041678daf10f6) (ReplayFast.packedGroup 6 0x10a45e2874919e10abe0b18d2d193e3444143802b1a9a32e420a8451181209ac02c82ae82c70a1c2218163091f3ee46784163850e058c6488c08866b34ec33d8d5482c7327c688802b1a9a058c68083350d95058e64f8d11197200ac6a68eab0e9a1c241438f7d19a6058c2b243f9a54234ea1e1c30f1aa10cd601581631a990c3e33e8d3a855f1e2c5e242879a8e00ac66b8d4c8147028c6ac42859c463402118cfc31ab1058e21d8d3a806f058c639402b806e00ac1188fdb144d08c62eb8d90836f108c2f2402b806e00ac604807b99c6175c22987e08057351c01b8cb9005606dc03d8ca700fa34ec54b8439011a34b47b186991ab9023602980850e0a3ae4711870d1a023d2c6aa407b9972351c0db802b006e329c029807d00f6334c03b80751a5a34042138a97011901ee65c8d47036e00ac01b807d02da076403e8d47026633c41088d0100f6096c2228c8b12950846653805300fa01e469684c1152e109c7c6413380fa351c6538ee918e6046c1258507098204cc46d4037997200dc037806700e601c46698c091a5a34040d6802b042233c41188d4718b2109c1428ecf19e908c62278ff31ab900de01b8cf104620c3c6a3423196b200dc678824b1a5a2f7c6808cb90462302401581b7084e3ab4142cee918e6015c04281211a75092e2228fb88463114c7dc4037997200dc7b88d0082c7123c6a84037842e302412d80371a5a111424f8d551a76058c0968c7304623c746a84037806e34ec119c5f5042e302412d816308461ef2108c2171812096c01685d7001201bc0398cd31a5a433c7518d4683030604696416383ca353410b8c0904b600b402b85d716b608cc1258445089e34b46a390cf19a60a1465c804d02760a1c26d8fe119ea1014193879503563a343858211254231cc3e783fb231a058a143c1e51a9a085c604825b005a092c2228d2d089e351c8678cd304660a1465c813b00ae2d645ad82870e0a4a840448c73035630bc3e78f07034a0f0c72e428783ca353410b8c0904961114696823303010a160f28d4d042e302412d8d4700ae3e9a125c1e51a9a085c604825b0466175c480812107f231ca119c5d7084610e46968d911a8d085e033812f124d079624c8c73009202a409681e51aa219f410b8c0900ce08cc20a809c8467019c096804904ba17ac2e586190fb206046478d2c842f1264639812d015207946a8867d04ba17ac2e580f316ae2d6402b802d08761b2c8628b151a221f6c3ec87dd054e3a5c3a787090f7e08cc1258089050e0a1416f83b50ee60abc3b790d7066a34b40b68073078e085a24cc0f316ae32546048057087604848688498992b019c0978c9508a2337e6a38cd78da632f66888c9f87a2357264ac043013932467988d58991f111c04e4c8b887234ea644c42f1a75321e20b8d3a98df17d403288910ea21e341258c8719e90c5e6348d59200e407418b83071a222ab4636c26b181119a623a867b0bce10b4334816f1e6a00e46788c6b997231a67f68d588cd318ac334877e8aab35e46aa8d1104ce33c402090e51aa231a42288d211a7611d46ac8fed1ade0c5c1838cb9155a00e4141816f1cf61552634c6d31a8d318e035804117710c366a38b5916b61b4c6888d59014633c412e8d01061a182c22b4c5f90420f8c6398c5d95ca32e262cc06f00e61302617c1b7036632e45728cd28ff31fe47344bcf86ce406c5e74c2586de1b1a3a5c00d00120692118c4790b9e08c43a5928c983f449c3e3416b876e05aa160c0cb058112ae06584aa97c3054472a46db884e1b6a325c26b1f8115562e3864a87231c941c841438aaa050a5efc0cb1ec12f760658d8a962f00fc58b43df87760f7a5ebc45510512ef62108bbc97ab032c6764b6f81962dba5bac0cb16e92dc60658b7096ef032c5bb41f5874207d21bcd1c522ad0aae1bc82aa8ddf00e43774603a276467a1c8c6031ac10b9e1c882e68fa30a6c3e84bcf873639325e6c2b923c92f1e0658d8297830e8c8bb456184ca35f20a1c56102852ee60658d88976b032c6af4bb3897612fc51848998afe488a449c2eb030a3c22112c22316be2d741128399043e0eac1d3884911260f2c17b4021912a218c00b8021035222640bd8cd4975b14dc2ce4bab8442087c62f8c6118b231ac63782a904ba21e2441c11112d5212e42580bb110505f6298817c95d3101c5744ba98a623aba5d3cedd0acd2e961e38c9e965f08841118225165e340c5988ffe97470f446814ba1818640425cfcf5b21492e7673b91a2914322844414b9b85be41220b5c17b02d52e662ba802291670e8c5b6488b84e63aea443c8b3111619044434b918b7216c430f48b38c92190c45948a18c8622825c6c42d1afd2e2e37392849713088400b8021044a068490181a496ab4a1c90c8cfd04b633a217bccf31a260bdc8ba4a4b8c862182422c6431089223e3998e39149520ae43e888f10560464110800f044a087c00e8ab901ce03ac0f3856d07760eac53e834b1cba2c5c8dc8b349573088410f8c5f18c20964631488f905604642d8800f0446170c112801d111e039c0f383bb07560dac1cc86ad16a9223e57e8afb157120ae415887c908703d464f482b816e0464110800f002e087c41591b91086026483c888e96ff08a4677488f8b62170c35981e716aa0eec1d58e5c9057223c2df85b10442)) (q (ReplayFast.packedGroup 6 0x14e0148d0100ae0004690805107c632e412f8355005e01f482185650112021c6a38cd3035604ec7908d2d1a762a5c62f800f1712219c26d878d19e901460008c891a4100b620e8bc4805300a465c80011a4201446048d3b085e01540168d110ac233c403d80391ee23ba46538c7300a6029c23b80850e0e39fc38783e9018a168c37740559ee22a5a016c05118123a7c669805500023484217807b005232e401c80850e0e39fc6ac808d18e646ac0168cf0811b000469084f319e20c44357407b80a230240148cb9036a06b46888e9f19a501460008d21005232e401c8b5917aa01ac6788e9d054e01446398f71194e029c69d8477023a35e46aa807b018e0a246a88621082a11342de8d2c80f711dc2e887130e221f943c1928d09e6354420a862080a300f402880011a4201ac0148cb9099e351c22a8595013e00a42fe81db08aa01667938d5880a30004690806b005232e43f981cb009f133c6a340379af23552014c5fd04422d645ad802909b600dc6048bd700d6467401f8ff11a8e3a741e084c10276070c58b8fe3068200940808e3b04fa155c1cc80b503ee03c201bc03718d233c201bc03719a634ec65e80011a421744217802f04ca15946ac87071cfe3a5c37d8eb71aa20a0c04640379a7617f41108b5902763a7c03a91671a2212ac153807b19e200dc6968f211a8e06ec02780011a4210bc0178053023e2c3c0448c730e0a011438a8f95004900de5ac8075095633c474f8d110bfa459c03d813b0002348469d842f005e01f411083fd00b22c3c62f8c73194e2a5c0228037010e116438381c710cd00a60008d2100523d146788d3b014a3a746c2805100d634b4604841d08021e3473f802d8df600b2052cd59059e41ea01bcd3b023e0004690842f01f500a62fe80011a4234440148c09006e3dc46538d3b152e10bc052807b01f724041688621057628c46a886791aa902960008d21085e014c0178d8522ce34b466981b11f1900de0148c091a222d6420a80371a5a112403c8d851a8e12ac03d8cf11ee200046908d59181234ec6538a9700a62b7c76b8707050639fc37d8d51011b40046ae4037882a00046908029181200bc68885fd00b200dc8bf916719a606c454b8f8c806f3dc46888029181201ec20a803680f72d645ad826519e2012c6758e61056e0c147244037981201640008d21005e2a5c7c4808680530884035803f1d3a0a9c0148f8302762c5c20a844d004a04640818d2d014a329c02f8f79080100a60358e9d0bfa46741e08b5917aa33c46698d63069e00a420a844d1a7634b40318036809f3dc4653403780023484200878d1cfe47bc016c7d51aa100a601f822100d617f48ce82eb004a0e3c74e83c116b22d6c66d832d0ca500060148d4d00023024015c21700f500a60148d2d000230240158287082a00b467880370f1e1c640278ca700be04cc03481c3162e1fcc08c8c73014e03ec1028fe31d1a136c193808d1a0209747f0408d805234b42f48287082a013c6538001181200ac0998b17023234ec034802d19e2070c3f98c73014e3dec153805f0b9635e4584808c826700046048029009e04cc6418d00826700a40008c09050e11446a384c119a600dc3ca8755005a33c420a8d2d005609744fb8fe11a220c9c6ac81cf06260dca046cd550aaa14fa027c02d19e200a4696800118120a1c69d85cb0056013403381e5025e340404c8b171af2073c6698d550aaa22c201bc00118120a1c69d84511a8e10540148d2d0bd200ac3d18bbd19a6329c0978b16805b31a40154029800208c46044001800235340168cf10052092c6964029805600046a6802d19e23d146888b59009a00dc6698bdd1a02097c02b821d1ea6351c0dd821f028e2d5c1eb8427009e329c572801118e6029401482570de2211c20287070e0a1374387874f1eaa0cac19481391fbe11bc69d8121018a031c1d0827306f9013e0168cf1000235345ac802b009a00dc6698bdd1a0217d47a28d1104be3ba46398d3b005206da01bc02b000235347a98d47005a33c47a28d11037601f45ac816d03ba00dc69687ff1a0212ac0388132806f00ac0008d4d088a058a016c02b000235342eb804d005a3d5c696402d805a00ac0008d4d1ea6351c03e8427006e096c1328d011a223dc474f8ca719a62a5c0d98211011900de01580011a9a3d4c6a3842700b20ff4016803719a613040d992b6806f00dc680802b000235347a98d47084e00b403e8e9f00ea34440dd8f71194e2a5c04640379a7600b401580011a9a3d4c6a390cf0bea334c0db8ca700de08ca000c0011a760b047ef8cf08003013c68082af1a5a0a1c20a807d00560fac69d82c119e200dc208807100ea34446538a9719a62ef476780008583013c68082af1a5a17a4134802d036e329c0388036809f327c1318287082a00ac68886cb19e2013c1608c7304830a641208d58809f00ac382874f13ee334c6ac813b21ea090471a804e8583015c20a83f8855f01e41574037805601345ac803704d609a46888bb919e100de01b8f391aa900de1578d2d00b234ec29f8f250b8e00da157c287082a2d6469d8f391aaa179c33d82c119e209a401685a10fba1c242d28ae3194d0a1e01581639eba3562015c02b1a9a327c68882af02c6099c24741639ab20abc0b18d2d193e3444143802b1a9a32e47988c091f72) (ReplayFast.packedGroup 6 0x16cc1408337049d00b66ae802d1812000469080291a9a00bc0278e7f1d0e34ec23b8c7302de3544028808508de172403d8d550bce18643ee87090b4a329c01a92a919e100d60008d21006a3562028c02900a2353203dc0011a4200b4604802f009e39fc0148d4d1a7605bc03d8d50810b00a46a680011a4200b4604802f009e39fc69d867b02de35546a88d5d00f71fec6ac405184d20a8c678404f805a30240148d4d000234843c687e9009e09ac13182690c26183c6888d0119e201445ac8b5b1b0a3a3c15382bb052e0c246aa90710cd618ac6a84051880634b2027c7db0e0e000469080291a9a172402786190bd2179c69680511aa9013e38380291a9a18340278d2d00a20cd202ac67b1a7501460008d21005a302401780291a9a127c65385a51a75013e3c680011a4200b42018c08806b39fc74b8f3521d611bc1418b68805b00a46a68cdf000234840148d4d005a34046bc8d5500aa38c46398035124a35440278d2d010a33c40358f991972356403d8d1100a21a5c6ae407b805a34046bc804f1f7e129202ac04f1a5a00b468080291a9a0004690808719e2099c6888d791c62355463980551a8e3efc03d4055805a34040148d4d010e33c41338d110bc60152043c04f1a5a00b46808085808200a46a680011a4235e471887f51aaa31cc03dcca71a7619ec94e404f805a340478a918b00d608840008d211c623614087804f1a8e029401f8f83004a04fc282404f9c62361408782b7054e3e1419386091f8e329c78a84db00d608840148d4d105213dc65c8cd3026e016c0278d11217e06bc175817f004a1c9c0208e971d5633c2027ce3118e6029c0008d21006a0f545ac8c631e9233c408c821b0de500b60148d4d005a33c4027826100bb028c688404f809e35440168059a1ca33c2027c02d19e200a46a685eb000234842e4804f0c321f6c73f84e118e6016469681311b3d01660008d21005235342f585c90986013e014830f1a9900b60148d4d0bd60004690825d009e1f6c7f583c30052353466f80291a9a17ac12e802d1a5a01b402787db1ab200046908feb0cea1d441218f99197201446888fbf194e017403d87fb1ab901460148d4d00023484755874d0f0e43b2027c0011a4200ec0148d4d04ba39fc74b8e870f7e11bc1418051009e014e32e8d50809f00a46a680011a4200ec73f804e80a300a46a680011a4200ec73f80510cea00a46a6825d0bd6000469085c90d16355469d90d9049231cc4348ca680a33544027c16f1a7500b669d80011a4200ec0148d4d04ba17241a68901026204bc6398ca701fa3d1c5de4029800234840148d01005a3024028805919e2013c65c8053039e021427e80a100da04c469d8d2d18e6388c7a384f2810b00a4680805919e200b4604804f1972014c0e78051000234842268d3b1a5a388c3c6832f1cfe354479a84f308de31cc0988c7e80a7013c65c805919e201440168c09005234040008d211a2209640428d4700a611346968f4118de334a029c05919e200a46808d1104b2013c65c8051005a30247c18052810b016467880291a02344412c802d1812013c65c803f00a21154795805386a2334a027c0291a0201646788051005a30240008d21009e344412c88e7099e1d1c6a38eb908aa014c042404f80023484027802900a200b460480011a421154192879d1f7e189469d868f05a21a5459183dd092a29ea030c3cd1aa901660168c0900b2351c22a900505aa189202ccc6b0002133c6904051882a0004690805100a717ec02c4051990e34b2016c0011a4232240168d590baa32fa016c0611ab200a4680802d1a2201447a28cf11aaa014c6a8862b000234842e685ef043a0f542f9869d0fa61dfc37d8d3a80a3014402ac001014a3482029c051005a34440148d0100023484029825b00a9014e028802d1a220004690805300ab33c47a280a480a7355469d80510052340402b80011a42133c65c86950bde00bc4108d9318e6329c150812d00aa438416d40518052340402b80011a4200bc6a3805119e2096c69d882118e6014c6aa8d93194e04b40308d911a5a3ddc19782a71aa21a5415082da80c317546ac40539a8e00a4680805119e234ec0008d2101fe1a3c6a886250df611240c0877e80a3351c2ec8d911a5a17640148d0100ae00046908ee918e634ec0908cbf1aaa0b1433a86790c3e35442da8eb11ab100b60148d0100ae0004690802f04be014401687530e121e4c82180891a8e06c46698f21010900b60148d0104be015c0008d21005e00b43bf87890e16410c0448d470362334c7908180805b014c67880291a02097c02b80011a4200bc03e808d194e34ec54b8087005a334c3eb806107d232e423a8b611aa100b60008d21005a34b40298cf11e42351c6ac8fed014b133c65c408d805a34b40298cf10052340412f80011a42127c6aa85ef1ae2334c7748f2118e6351c27084cf1aa22d8465c402d80a633c410f80291a02097c02b80011a4200bc3e087a91eaa334c1538327011a1e54385802d0112021c65c81ab0232012c09d80a5107a067a052c07d152d0236014828480a700a4680825f00ae0004690805107c632e402987071cfe3a5c875828300aa34ea042ce231a5901ee6808d5507ba3aca02ac0011a423cd423780291a02015c01788210df631cc6a880451f16197c6aa8d93194d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9400881fe82df079c2e0856682c70eac59241398676444a099c3b1040104a62bd8fac80cb01941268e22822704ac8e0400f801e2b92081c00f15d904060078aa281fb003c59540fb801e16da066c00f01990046007801081bb003c46740c7801e2322062c00f2549029e00788c2814b003c45340a3801e11a2046c00f0cd902260078888810f003c0894085801e20f203dc00f0335018e007865080bb003c40b4025801e009202cc54b1d4901562258ed8809f0ebc6e1402d9646319200bc521214d003e43e802d001e16fc2d8822100aa0164098805d05a60f3c1e48659002e3edc4438b4d009e3972030c4a3164628d202ec3d100a901660168221043e2e445aa40579832369c6bd825b185901560168221043e2e44028ccf30077353c12e8d02807309646d940359b96369c12e8d7a805b0b64007402987463aa4324902e804303748c88d6d04c6365a00ece370e61005e2a885531cb9004e25f9274801f16c411085c30026005c1e88699079e0f24348800f03ce397412384151b6e1acc5cb8bd1177e2dd45c2887717b61b2c2e590d715e62edc22592a2801f004c16a800f003a039c00b83c9079e0f444128b2f004207a472e8693166a2bf412c882e8043209400982d51056003c00e80e7002e1a4434c83d1059e16fc2dc85b10b863bb443e8bab1b1a0d7c425401780260b5416788250b7e16e42d88221001e170c00e803b1dda21f4415801701ce0084014884b228a437a014cafb00520f1c55c4021905608844308863107e00d44324017904a004c16a882b0076170c2d885bf059e16e4776887d04420eac01c906d002e03d48e78864802f170c2d885bf0b723bb4110800f002e087c44a889b0042007c0168b65013900e6110821f193a326c01c8259174900ee43e882500260b5441583bf03d20b3c110800f003a00ec07380291096437c1228b311cba0f2c8cd403b877e07a4110800f0756456472e85590d262cc4752825b18f62b6201ac0bb048a3182017d0371cd100b61108d03048a2cec44b40138026232a014cafd10a22ae2009c01307520eac1d383cf079616c42df8659043e354c321884505ee2202009c02d05b621f4016802f007639742ac803510de091c2b185510b7e16e43398221005221ec0098051009e190433c88bb0ac615642a884a109223d8c5dd40518b7e16c4110821f0cae0a8424984a11ec6111c606402987a200a201dc03503d221ba016c0350b7e16c41648659005a07a45258b4c805b16c42df82c90cb200d401782211cba00b401d804f0c860864430404f96de2e0412c8b928077086442f402d8b6216fc164865907a200b45ec864310e900d62d885bf006a0b2432c802f104a20ac0278e5d16ba2d341e88643114200ec599404f8b6216fc164865916be2d3c1e8864311422cd401dc35f10e900d6102802f104a16fc2dc85b10b863bb401a80f500732c445898e5c806f14dc75740358b7e16c41108223043e08941e88035113612fc2ba858d24ea1f1c3e5887f1c721c7c43c885900fa04a405b82a50c72195c8698e35109100d62df85b90b6219cc88d8657112e19045a78b4d1cb900be2e185b10b7e0efc2dc83bd1dda0eec1e488250442228c437889d10fa03d41228cae805b16e42d88221170e2ddc12e861f17a500a6110800f03d239742ac8b8716ee3a9412d8c7b15e9004e5b88b9504b22e0a005c34506820e62000c0011a4200a46a6800b085a34ea005c0011a4200a46a68013181200bc69d800b0e0e39fc74392b901fa11bc6a88c731aba0a8434b865c8017327c68880290002004c016845b1a763484604802f001635342d2864b194e334c01a80571a02182415c9166806b00a401680010026116c22f8c09193e34446908d4d0c96334c27b802f001634ec2d28ca701124a840d581b518e62e2462e40138016000469080291a9a17240098d511a7619f423a8035171a1e9401c803b18e632e41208cf0806b00a46a685eb0bce00dc6804013a1ca33c40098d551ab21a2c31780011a42002c2ed8e670cae0a0c2378e6e8027000469090e519e200ec005802d005235342e485e7002635fc30c846f0fb61f6474b8eb90fce43ac1418d3b0f4a31cc01e813110d2489c0758ca7003a3dac1248d2d1a02112c304919d16d6351c12983c1099e0a9c6ac8cb90cd6176c0e788910c521714352834e802700a402a8d4c801700b40148d4d0026354401a8d550016302402a80508017013c68080291a9a2d645ad826b04d234440058cf080a3004c6a8804f1a0200b40148d4d00023484035805119e2099c688830d089607546968d3b0fe631cc279929d0efe329c75c82b91f522c240318cd280a3004c8728d50809f00a40278d4c806b00a46a680351a02013e131825d00b2302201ac0291a9a2d645ad8035001635e467882691811004e0148d4d00263404131825d04c2302402e8cf08027000469080291a9a004c6788269181235e46aa86691a75004e0168035000234840148d4d0b922d640098f391aaa19dc5dc804718e6138423d87830fc63dcc1418316806b00a46a68d110aaa31b2009c0291a9a00046908b5916b6004c004807100d601e46538c091a5a09ac6888d87006a0a641498c7312c6018427040359b0e08e411e83010b5216ac73a825105020cda005c5df0536438c11d800b00120c241808fab1cea) (q (ReplayFast.packedGroup 6 0x2b0a162d1e913950b064cf82bb874607ca15cc39f16d90ade8e380a284a30944566428992d62a6c5658a670dbe28ea128c93504a2280c1678288855f39a44d8425184a2280a144c575159e004c1648a6a850f15d45698013148509c629691cc84a325f4542893501ea0ee429690a6849b14a480d8fd28497421c1278075042909260778fa507bd05161d68e4720f2056c2a680cf014a01641c38145014d08f62b49108844b034405241f38dc239dc3d341e58e661f1c3d341378e6638e40cf83a5222207cc891813700621baa0e1c16d01dd070607d926c833f067c1128871031a070a0cfc1c103ca067a11dc5e107e5070629081c08387070429081c3118108960e085210449067e0cf81c084670efc2c082331029038606880e1004908e6207849c833f14840cf421d8efa160c71d816f821a05ba0cfc19f043a216a119c00f1d49087646081c1044a21c42c09103104e0efc8e2821d04a21eac44f87c70146163c25a88bc84630eb4042422587b60f640f185750951055e265819702ae3f52111c3bf011108865ce8e68843f0efc02c8a7c833f067c46381c38ae6162c13887c68383067c46341bb829e13620cfc24b033e070c0e0885b0ad6403453e80b7028e088c1ea83db07b209220cfc23b037615dc289821f033e05d441d419f8376144c2bb821f02f622941dd816d03c2070c1b790090702067c1a7421f83c208ca0ddc1bb115e144443881c303820efc0f292852206422445e8827113e02f4126901f204507960f2883a8387070410f81c303762304457885b051214447e982310449087e0f7856b14fa051c11d822103c615dc10f41c1838606ec0e088c1115e0a2428884bd095e087441388bd0f5a417c4038fd310b507060dd88af038232d20cfc6b7033d07062b488bd0ad208ec2b582390b3a1434258882722060704438423b8386230211cc1e110a612c414341c18aee0702118ce390f2d088e94288bc833f0f6c1eb819e8437051c18f41c3843608c40e1421b90b6086c111905f1179086e10d88268447088c10d8579037608e4409823b0ad608f211cc1c30a1a15e442d856b201a29f480a859b016e051c37383d507b60f6426987af0f5a1e7c40384830c823aa444642238436070c28681bb044608e44268813043a1ebc3cc822505b2215a124c47f0b5e134a11cc1bb08de0eac12b83d51a2d08961ea83d70471088e0e1850d0af206ec1ea83d704461ebc3cc82250ad60924454843f0c22441c45a42498ad6086c0e1850d0af206ec1ea83d720be206421f8611047b441c40f422584461ebc3cc81c30a1a15e40dd83d507ae214c426843f13ba184437388568447070c286821c8437070c299850d0436088c112823d106a09243cb82718f560872126c3d507b202f423f423d8386143411e87af043908f61128223038614cc28683d507b21e643cf824908fe02dc05e900d10590896111821b038614cc28681bb07aa0f64454883103ca087442687af055e4032111c21b023206ec1118225115208ec4564225896212f445a42238376070c299850d044620c40f290391099088e0e1821b0a661434258883503ca40e4429421b83861434112885b0ad229f40a38e35038614cc28683d507b6134c3d787ad0f32201c10d8223049220ea111c1bb23fa221210dc5790376166c37391fd111a12f444241c38af2086c0e1824d07aa06ec138846f04461b9c30885250479088e6a48d2306920fd46a78043087a302a0e1c22304e206ec42681c3056d088e13881bb0446093215bd099115909c62ce86e704e23be437381bb1152184411e81bb0a4a22a211ec3d507ae08f2157c79f016e11fa144c6e7119909360dd859d0dce215c1268224850f07840f1881322062102119c3db07ae08ca142c0491c8109f62778ef884e33be445a425799ee3f9c8e5425187aa0f6c7648e68849b1494456424b83761494457419f833e139a124c3d507ae020422042438d8e0002120c3f507e6002475a423d9a3234fc7b18d26847712bc25b88188473184421f4223895e22ba0e1c3d507b2070a108c56b07621ce400781fe837706ec1088239044608942898529103a06344084239a20606ea119c19f0f6e13a20ddc1bb10e107961ea83db03c908761ea83db09a1084608c8223042215f4118859d01aa1b9c10e42318a1a08920f2c1e5222508961ea83db1d923f4a108c1bb07aa0f6c7e988070f5a13442868ef90b3a21ac373821110d9088e0dd822190e203f442d421187aa0f6425b81c2837706ec10891e910b5086e2b58596837706ec84c81bb1df2086a10fc3d507b60f64391421b8af6087c11081bb03c6165c2b5821b074a216a110c1bb0ae2165c2a7854d0aee20ec46084071e32457472585030216064c79f421f83763abc2b5885b043b22f41d283d5119a209c25b80bd0909086e1ed83d9042f1de49034211837641d20fbc64121a5079681487348387190423e41bb8a6e20ec29881bb118215dc0f1819e837714c40dd8577118106ee3db850d037623020e0c3d507b60f64814854883770f6c1eb817509d106de03f8363038106c61d38ee6835f372c62a825f1b6506b692789cc833f0f641ed87748337148c73490511016150c3d8802280c301cc760402d80c200b20c0c6ff0eb21c7c309807f216a0da4823828904e105be2c184650ada02140b7838d070a) (ReplayFast.packedGroup 6 0x3082267c26504be35aa12dcd771b46096c615445388a6019c77e8494878b47641e2826123510f16674825919f900e602183c4806b00d401c826104ce35b21a6c4cf035f06bc1a68c2d04c6369a270cce509c2099c12c8daa89c336e412e8d9a807300e46cb44dd9816484c63a41b99a66341c1308cf8824f3f3c09384bf1481069e0d38bed17f206e460044d3893a130a185c5a90615133e5d984c2880715fc63b86b51e0a3cf403685090202100c04e44c393b20d8c50c44c183d63a52255ce85210e412c1279097232d12a631886728947499c93f816685df157c17783988943032c1d482931ffd126624c8950893b12fc25a8a3689330f2c51244918a6a2c82197c14f0a460cbc2c4448f887a10c46184485804639e488944838cc6496223fc54d224911f6296897688d314ac55a4441a3a20af45b2443f8b0a15046984405897e12d44e1440381c612520b2c16511b232ea200c9f10796252202fc4011c460ffc02f8d030bda32a41638d5687f312b469e43eb87d60fe420d8b0087f334a421a8bfc87d7345468d842917f50fa60f5920e87c73a642eb8c0c87bb190434043db8a4235220cdc8df123e053c46f819b123d0d361a681ae87b32cf42c743d7a2f6195a1eac0cb23650ec606783b0879b12d456443cb829e066a1d8c0df00f502d62a780b486fb157424e41878322061a0bfc0cf02fd04ce1d8854d099604cc0ff80df02cd0d662908358830f061c01243598966190436e88071012202c3d6879f0f62161c2a28543090241a482e43558f920d94309901886a3150c828423186b22e6a0abc1570461005600a800902cd0cee01f8bb08037006c09e8fd8865f32840db43258a4214a44bc430fa3e64162186c015082505fe06f8024800f05fc394800686133cd43c286bc860b0cec85242f5829e4172162c2df06b648fa0e2cb291c6e1f142ba8b44814b14846a2407980f2071416480a505ea15a481a82f500f202941628305159e15a449a830901e649fc01b8313016e2aec25e830e861315a401b8a8514062aec07a84bd19450c1605282f50ad20b140f4857d077e48dc8e28183060a091c2328567099a472479e8128860b14dc06a42f580f2029418486e705aa07bc49a80ed06fa31d2068c6af192d01e605282c5060a0c344e581e720d6403481382cf05ea38d40688e4502a600940a385690af6119477c8037010e1ad428681d303a2091c31280790ace30342629051143d0c16052830d060a272c162902702a6403483585690af640e4232803721ee091c79e903a861b272c05282c5126a41ac2b59039006e2b0c54e8acf15760e7c3089128860b03f44e54301896e0c12144c3ab05110bde7318f130fed0abe30990448513390c1d690b281c3038473940a5814a0b3c49a82af05920a22157c2c9055e24d410c82f70aea28044ef9121130d0bde51682f6855f0b2449a8219055e12fc50082c114d10abe1648219058a0c04455827f055d0c061648219058a0ef418085750dd24224157430194020d444e942fb861a0c9217bc9c90026267a157c58d0f8e38e415784e3159d0abe7348a4c850f163473b8ea8814b0b1417b8287014a2b34162893505aa0abc4f28a43058315d415d42af855e0e9413f81f2855f0b0445582ae858309fc16042af94062a7439e8b28814b029416a81c5865e24d2052c2d5014a0dbc1b88355038a267c4c989b1055e26dc1d18229100e0b7c17d41c586e20eac2b68e7324e2309453e800102a607140e981cf01c20854038807307a22e8c66a8d491816007c69784270f8502964e5856d1ce6456417a8a7d01a21a640a980a501c208540338071236e28f2112c58305ea15b40b78215044a2aca143c2f7060224d41439250866b184c1b286d6850f24d41e58335050e27944ef82732242138c4c388091ce61d8405b87f687972a0c00b8a00866b24d471a8335097e3f4c1e1c80b0f622bba1e0c3a5071b15d40f9434d84d6308a19ac33513910c0616289350dd22d7c0b189cb06020cbe8a98a6a86030efc044800d0b063a948f183a901c60f4c63a84f524290a5e149829707310bde19782f706022b3449a838d15850c0617b893507560c044b58a9b0d5e0b5451d927116fe299a180c93514062a1400bc0f50772005a17bc93505ee0c044b58ac1138e1cec54d4301926a0b54076837d0602319a17bc2c5126a0eac1a682f72166390c16a83ad8a96451a1a6c34d158612d457787c71c723aa4535438d896a280c4e58a85017a03d4187437d86fa02fc05e899e86fb297c05d89c0865f0cbc56743638aea1c0c594435193f6184c3209044865f24d4197834f8dd234f21a6c3bf065a02221a2c15b03b50cd64d38ad3130d0cbe25f9184865b056406f928e8657113c34d419f8db2383a003c19f000d0ca60cf86f8864b067c3dd4317833e169a186c19f0ded0b164be830d05890c4e85e90211d2100b601684a28623091c7a6430f9c66445a186c21d2072087418489351c6a409c0a38a6b07463be428686e1100e1cbc8fc8a3c861324d45678ac3096e190469a8f5f1a710c1607a81250e361c7471b879b20563672180c4b515850bde55486c705d748bc000421d843a25e449a853b0a5225ac128c6af1a89087610e821904a10b468a186c2843b094449a897d043a1ba42968b1c843b0b1416a8a8507560efc5359095043a))) (q (q (ReplayFast.packedGroup 6 0x19d418c802709b61614286829b077e09dc1d591eb228e15047998ea5033a153c20a84f91a7a457469280010d1a1a2416385f107fe34cc69a80910f26171c7ac42778b1e1f1c399802704ee42546a1429b867a0a6a19fcea912290cf61d5857f0632009c2c285411e6634f46b3914722d63bd49478689094600b42288110853714342c787c70e660c64013833d06c60a6a19ec31904ef009c13b43379d52278a191cea9148d0c6616c8585069d0c562968960860f14348ca42ef8a46260215fc4db05430b4c0dc429b93c644744c5427b9316278c57f8a0884ef23bc48a85211255098e5bd88ef0186245212fc4b3096a23720e0c00d038102c679e80b084a70c541ea423786e20d120ddc529037501962fa806483630eec0d8422f8ad600da0dcc02700f105962238ff48227019c08941438abe050a0afcab509722b2201fd181007e17fc5744157880e1bb427941338c8a1a0203dc07b1d49049e1d7815f03f504063208a70816b38ec1c480b5156502c67828100804f0b240134099a39a248a013c2d5004d00ee6e28e18804f00ec27e80271212026429a83da813318946a78613127502461e881b880bf14040c991b480a30eec586403b89fa009c1d4803b09560eec1e9805f06d604cc0b2403b89fa009c1d485850a4201446a4854109fa34f4013893b09fa00d48e88f031a9e00ec33e8cf30536354a02fc4ab0afe361419f833d0a15014648388d323d2238471a8359120500fe20386ed080e15fc8c084e91f9212a201ac93b096624ca013c2c9007e009c8e88b650e4a03cc20382d50a0a0ea4028818d0a6a0c6403e82770122156c77e827b00be3cf4093803505363edc2a684910f223c6202fc0ff08a5014601f802723a22d9439280f3080e0b54282805f00fa47d471a80e307da010424a80ff08ae14341ec84bf00a2026202fc03f004e47445b28725080e0b54282853f0a1a017c69e84bf016202646058d1304be340a058c2d522b60a6c07f8c0d148102664a791e9132d017e16a8283078e2e8c60584dd1a7a34bc14c82a101c612fc2fa8cf3003e354c0cb894f13ae173c8e68af6807f00fc284802705aa100a01fc03f0a0a063416a862500be02c404c8071237e094c08ed13510b902c62828027007e0b54312836f0956139a02fc18d05aa0ea402f8099201212aa04cc6250699017e0c6862506de353c6548c0b09562e8c131811f09be141a01fc5050b0a15041ed4027823a15fc17780270a12019c203803f031a02c201fc2ef004e14242038067023a14141d4809924d249fc01f83bf033a0f4c1b9805f08aa45743c085f902ad017e177802700ce026493f83bf0a0a0ea493483d3033a0dcc178811305aa017a0abc6c523c20c8a02fcd4f19e6172c02f4027804e055c1778f71031a49fc282822e82af009c0c682ef0a0a0b54269815706de421c6a78c0b04c6340a0abc57f0a5606ba013c2ef0a0a055c7b8802724fe08be16a8b5d1816340c269825f003e344c1498e61078e2ed2013c2d502ae1894203841505de3dc428283a905060efc0ce819707a60dcc01382f1046e08ba11fcb1917fd08be6818d2f003e08bc679415785de14141d48157057e3bc45ae8c0b24ca08fa15fc2ef0a0a0b541d48283077e06740cb83d3210e009c1b9823716aa0fe46a78ba319e6105420387bf198634ba11fcb5f1816353c261826304d6340c6899087057e0cda0abc50505de055c2bf82d50a560fe411f840708b63f7c5aa4157a2b206740ab837285df0b5408e8505094a101c1fc411d823a127c1d48307031a49fc177850900ce09dc77e8341197e03fc87f43418a6a0b5422b8f0507f509ee1b78371078e072413d42ef85aa047424f830705de0c6629a853e860f047416a849f01e63c0c782830700fa02843f8804308ae14341e683d8860f1414183845b07f6012426e430785aa0bbe28283f8847f127469e42358776067a08ec235031a0b547828cbf047e047414c80e91e720c1a11fc2d51e0a32fc79e8235031a14141d4832d20121aac2558fa1047e0c1a13dc2ef092108d616a8f05197e09ec08e829901d23ce418c411d85aa3c1465f8235077e0eec1e384ab0a0a344c6548d4f1a0631d4130811d098508d616a8f050a0a0ea411a83d316ba32a463a8bc7047e046c0208c0a846b0b547828cbf1e7a08d41d482a510360c6640a830684f70b547828cbf0afe47ac13d83bb0956157414c830684f715fc8f581e705aa3c1465f8f3d046a14141d4827b05320c1c2558baf066e0d1c0d886ad10b90c1e16a85050aa909ee0f382d51e0a32fc1d4827b054a032c1cc8319060e12ac6c283430682152218cc411251d0c1e0f380cb07323cf4782831905ca0c1c3f7885c863308fc02081af093109ee16a8318846b09ec16a91d50aad017e14184db18ea33cc1fc8033082a101c11a8d2f0e8e3ae402f455d85aa141473884e907f1155e14982d50a0a3c1465f88150aab33cc01d84d28a9312ac7d88edf1e723c147f7453f88ba11642eb8ebe88db3f7c236452b9b0a1c9403880b08a2316b43134509a37a06340504507942a0d8c4e8450585aa13f62c286e889eb35e48f344df89be0d8c3088a1689e715fc27484a51f92142c36084a889d3101c76c43cd897e0f320cbc57f1d4a065c04244e78fa22d545d98d3c899f36b49318dbe84b7096c2678c1704b2) (ReplayFast.packedGroup 6 0x58e71a856d12b6447c8fe814720fd04e61df836b22d242c2091c2fd0272058c16a82fd074e161413785430ae60874119852111de268c44183a300fa1b84403880910161eb438f87b109a22d0c1f289bf16ca474407986892476048a137c3bf056e070615d89a282c70bf409c82d505fa0e9c1df81e90382148411988ef13460aec1d181630a861b8425d8801100e26fc3b287ad16ca474426880f30586198c33783e51e22450c03183b520b226ec2a881b0846715b453e82330401058e5e181630746307c2c741c185fa161403c85730a3214ec5e582bb02c7058c4d14139827238d416d4139939e23bc25f92170f961c7c3ac86ff027226620c4c56308cd02d688180b4830711cc887413987c201fc309836904de0aa472d4109804e0424538891512b612fc09c4109a3d2260489088de816b02d403c8573145902d60138b6723d2454c46f40a78212160c8828b4906fe060c0c480fb038202d405344d58d8e000453c86bb1509134e4d691e912c1130e291850f12b912b653586bb14b512a617e8960893f145c03c449d807a3c3217cc2df076a0be224ac3ab24e10a36372828c873b0b64374839c84d733948388a50830b06149224269891e1252133c00d001206a212cc26904d6099c12c8db084d736541308d6884d3371c6ba825d1b410996135826904ca099c6284269985209a46e3426b9aea36541358c14891f12742478372893b10ac21b8439186912666228def084a30ea24acc331885124602683f6890701dc0d0440393c2100c4f7448182763b8a23ecd8518190c960d5832488e3076c0eb80970a71118e55681d685f703e407b82fa88a7288416f8a28887f0dac17289910c3e43242fc83de882b0e84842441182a24904736907c864b1474192440384522752175c6c705d62aba003c149000d0fe61148a2887b704141ed436d86da0fe21ffc01103b90fee81187b317c10fe61728a8687b705540ae8024875f184c1d743d98a6a465213ac4630cca18ec13a862c87ab131c28984d4879b101c77a8ba8842f131c10b43318a62115a05fc1e30aee144c263833080f7160403d40bd817e0b5405e43c380c2129a05ec97f017e25dc37382d9207203b405e8c74875f19fc23c8e5a871314c48c143739bba380c2198c44869f1f7c3308b788603117c2fd8458817f25fc4bb89810602197405f864111be12dc69a40bf817e403405b864112b60e8c75488090ec2416c1668960817f256c56a8942817b0d3c05f80bd12790d3e46880c311a90c064bb898106020d3c07e8948869f0b4c1a7430185921904169834f201a02dc4b0830111bd0d3e46f86a912850d1635d87f885fb04041638ac30a320d1417e434d897e23d21a2c101058e2b0c2b981f307460b545324091874a192413980908683091466e433d86d609520dfc07f037d0cc6238877685270a4c1c143239dfe49140b342c7858e040403c8519064612d42c2853b1a610c8e191810100f214642b9858b0f8e38e419f432385aa040403c851905f90c1e35d8a2a85fb16143748b1c858f0b64881810105a60c1c166827f09660b1c28c85870f8e38e417e8336858f12cc13f8a6b147a191488a82c70f950c1e56782cd1412060454542fd83020c8a0bbc17702ea27d20c0c3b916a1040601a810112ed049649890a514c50406183833d006a2b2408084bf060e485c3e58027006a29940c08a38820300d449940198032163a046c36107360b7c0a782fc806b023410c8101006a2522080c33d0aea00d4183802704be16343e387cb1302237c4ad879b0e3e1bfc0924035867a00d45cc8330806b0cf418380270f8e1f2c3cd871f0dfe040401a84b513c604945044101806a0cf418385750201049605f86450902049434084610905040625a80270b0a1ba432e8e15050e040201ac307067a00d43e586ff004e24ec48a8645208e242219ec2cf01190cc657784b314110c1e166808c858f1bfc82342ad876a091415642779cf216220cbc17306c22c7a048d11d018647ea046c08d15020234048897682af12fc58d84e281230244046857f004e24cc532847d04e60e8c85589ff23d603cc0ce81f30dc22a9c2a38801076a0d843b8876524121dea048c08d1502440c046809113fd049e13991ec812302344bb852d011a0b648e69279240203cc0b68091154e055c0af4091811a2a9c0b682d902ae10fa046c091096612d419e82830682023425688dd0e42246432e82770afe101c56a83a304e6200440588ed1c6e1ec41d5830711f20efc8f591471d4a06745a585231dea2ac41638d41076a33fc27c877106620002046c341012212d448d8341067a0a0c04884b50b0a15fc19f83ef15aa2004405840711de38dc3d883ab060e23ec1df91eb0336451c0ce81971b6a153477a812725161fbc046803d0a02186c8a54341867a0a0c16c865d0c9216143b643078aea0ee4106820b0b1603cc0b68306867b024425a833d004e245219ec2d9012212cc18cc2d314e10a6e4a491e9131502461a0833d01220c640138953148a190414d433d8632024419e9095067a009c1a283ab06b229c21a2c345069a1aa42968958869b14b449e43458b1e1f1c3998e3923a6268432086dc867b009c390833d06830f0c754433d804e235414dd2170f8e38e436e42779d52244a048c0910632009c18a8b1b064502462908d310afe)) (q (ReplayFast.packedGroup 6 0x26603e81450316007c04c8149004e24cc2ba8d9d06c62b4c39f84050e6604920a4c14500fa007c0c580990356052400b893a82932b4c477852115a6009c1dc8575214e162c6b980f301ee03e43e387cb0f62208c48a8b650e661bfc1d0892d217207c400384b90c2203040a48137241a1a14194863d022318fc18b41098576238a04cc0270b0a391c455854f20f245ac8788f3d1e0a1ba43558fa080fb051403e81010132417c29085750b161f1c71c820d02123f4c4a141098aea12140e0409983161484080857f20be046493c80f318ee2d9435a8f05081a02c43398633013226044a1883900b502662c291cd048e1504374861d1c4238245e48e1d036219f4558407d8316026403e406388ca15fc7d690f7081a018c7db40998202009c0c583b90aea15fc2328833002e14846b990a70b1605b407987c716ca1ad4399824711be026488980ef11de15b427d407d8202042401383b90aea055c29090a70b1635cc07987c702da2d9471c82470222079c2b6807c82af055c855407d80fa02620abcad305dd026604c88de828b062c00f814502ae27fc16c8371074e161437490091a2602d425586251a7a0a5c6818d4f097209844e8429793e646b44eb415782ae27fa144c83703e5055e455802713160e944f191530521051600f81570512007c4a4801f004e278c00f818b02020e8c2968027074e0a4414b82e506d627648f486e11316201c854872f028a487a14bc10107460a44296857f0b0a0a5c3318c771f5a49fc8fa8f331106352214bc3a313b227d4370880305590a4685181f282af055c144c94923d2040482f898a82af009c4f185211412055c47d423f900220243b8876105ba45cc148421f858e25f210ec2fd12e9036606c81b8842709cc837420d85ae06e2082c5350209082e17e897a83930bf44a341c38b1a44541a64139a26a3cea09bc4c90d720b8c34f405b877215d46b990a70b16016c07b87c71c7204da082c407012e2d9422c8107020a04e209bce63026d06be2bf908e8317015c53a4189828e00c209cc3ed004902d604b837101462d9429a809382ba04141ff405780ae007c4f580930aea02d406c8138816b15d416c80b4827328b44d640b5816a28b415d899a816b16140ad928f01a61ba457c4093803e015c4f580b50372468c3e28e37225a1f1c01383712136024c16a81388127468c3e387ab0a2e15d41d381f30126394c1ba82e5028e35cc93981c282730e9c45580b915620d6453b40b99c8e15440ad81e706e20e9c1dd82e5052e095205ac01f027227aa051c53510a9024e05189a680630dc41d3820b041a05b407981d708c6023c049838f12522432003c3a1217202e40f88031000d028e0b589a480af007c4b0852d05fa015c82f89ad13d615d4239858a80af12a44f58575014602d40c482d5062a015a05ac0a313d6062416a852d0aea02d20c4c0a313d643f409cc5750576291a051c4a90316028c01381b9098615cc09c88d712be24fc25f9060827304e40c580a3004e130c0dc817517321f1c3e4872f213623940df898e8273062c0518027128a06bc47940a3814615d40c4852d17321f1c84d813911c9062e0c58027037245442618573028e162c3e387ab1ca5062e05185751236291c0098a8a8313235c4af801312a5028e4a288f313d20ddc4ed4005800a2bc203ec0f3074e0eec17281b101de2bc40c486bf09f646c478286330f99007e00f807d031a478c26a407da206007c53a807d003e12a44b0818b0986028c71a891b035f130c0e487c7213626b2051c0a30316242c49a816f11ca2ce43e387330665028e0c580a3035e07262c784bf16722a0a0d7c7c70e6626b48528a468317246c013818b15160c14523418b874e08cc4d641399356055c4cd407da206007c53a84a912c2161403e821d01460b5409c4145828e47e209cc5190ae602d64d6891b215e291a051c0a30272135203ec3a70466134a02bc8d7127e42bc4a9401fa206007c01382c3016a06e48f186c700021aec547401f803e02d448f401f85b60724161818d016a01e400f837f043e15cc8568a52803f0efc16180b50392015c2c18e3b01e6088c25d8a2524be06bc4da807d10b20f4400f407d80fa025445f4057877e0b0c05a8583144a015c0d7925f24d608fa02bc2c3077e02d451280570512092c721818b028a084c34b904e85131a6492f84e080af0efc8eb83812202092c02b8c79099d072616180b50722072410fc4b51531072614483ab08ce49c41f0824b03920f4426841c98392073c10f44d190e63392233c3ab22b21a6493883e1049613821f0ca0b212a28721c8c22505850dfe4ce9095135d0c1625f830486ef14b40ab42c3816a0b0c4b491e913690b0e05a896905fa05be2c183ab0efa05bc8f541af8b0636141c88fac828b01c485841238b560a0202bc057201e06ba088c8e309c623b205ad103016a04440a28122856f1aec4914123877e063403c83711212469c12589230d8e048a0a2c3bf2112063403c85850dd20efc1b8818d05aa469c36380010ae6145c85784ac8223063403c811106e206341df91a70496266436389bb02470d7c1228b0282230efc84485851c8e22ac83c81450dd2152c8f58f29022102d688180b50245058e0a38e528247048c1d385851286237c2908163043a09be119810082c7058c4bb84b506ed) (ReplayFast.packedGroup 6 0x7962a582008393070482f81c9044215cc05384851369008e2b980231f4614520e4c189011e07220e0c189038215d40f28101014a023c0a2896483cb062404780a5039308844b441c1831202944a481890202029485d8096835f492c0c5418985a600620c1c3a7087d05e61da821282930eac13741338a1a123a08fcc1312e104261d58232820f041c0d740a78356023a01ac2f10069001e178800680af0bc402b40a583560bf200dc1eb0035004e2ba801280fb243c6a8402f8c2608a48488d96803300640178575028a04ca02ac01914e2148402a802f003215d43d383551425015600c8132805f047c00cc03f00321abc0178535014900be0bc807d00f100660538019058227e200cc0550a3e12ec00c85750b0e1f1c71c91fc803300fc02a84bb0032029c4f88109028e29f4947856d016e00bc2a28ea713fd00be28f802e8213147c1a8802e80ab05e42908019014e00fc47d891f0aea01541f7802e80ab0eac0f382470ada07fc0a3905100aa11942628efb1269006629080a7007e00641d1838d029100660c184bb00320b04084418382f2029c47783a1052105260a489ec82f30b640bc4181a4ba075a0bcc03f02c716140afc6e91589055e2758a8e8293492c4c24145873e07ca08fc0a713c5000e64d8003023e2fd2099c03f14a50426053898a816b098c49940a7831a04cc05380790ae6143c10c801f23c602d4734802f100e12d437e8109154d02d628780b5124504ce1128132814f029c099d103026600fc09b87330f8e468c0c68078826f490448f90a514a504ce8f1818d0b06272c8d183bf0f8a3a943da816d1ca2044635d89ba82130d6c1bd40b586b60d1202ac50f116d00fe17880f7003e023c0038573007e015405a88ab0a42162c3e38e39066e0a2205ac2bb1305015617880f7000e145c02a82f1011e03dc02b83b9000e15cc26d85850b1635cc3e3816d0f56058c09b405585e203dc003805509b6127a02ac2f1011e0dc407b8057077200fc003857309b6161485390ab1ae603cc084816d02b6391c11b811100aa14e201fc2f101ee001c00f803f0a42443c3e38e39016900fe17880f7000e145c01f82f101ee015c1dc8133000e136c0478585221e35cc3e3816d0e6637540a38136807f07bc17880f7000e15cc01f413786e211c2099c2f101ee001c26d849f0305049628b90aa8223077c0eb850d250103de047837101ed03ee7418a6081f3112425240f78b0a48a206cc9910c45034e0008ccb09ca3492047c08f05e20b2401a40b5a3fa278a047c08f05e20b3c01a408f81a60bf404780d905e200d42b980b512ee0b3412f40d985fa04040e48975041625542ba88b2812f025c4be40d38b0a034c29d852109fa3522069c2f1006a1614220854118261ba46a440c18fbe0d3c33086db0d4d02d617e895b05fa0a1c4bb40a3884637da04cc0751ecd025e26d86c71de60002049c2e5074e39d4578408f85e2086401ac08f000e062c00f809301320b644a48097006902661b583bb074e16148d740979c6e45c446f4093811e001c26d801f0346252426d85850a761484666817b12d901461d38050811f001c0c5801f03020bf428c8b390f8e1eac2b9829b03e6394c1d1814722a2278a03ec3a30ae607ca01ac7c52345001e01a800705b201e201ac2a10316007c0038a030772078c1d3803508de023c1b8865d012629a41398ad51392056c83c80b700f9024e53584b32311023e237821e806b007c0c580071406023c5618a6b01260ee42ba80351392025c00b8934806b0ee42ba803515a624d404bc0d30f4d023e00f818b000e023c5014093a0be01e2047c21d14d600d4047836b12fa09c4555408f87420ee42ba897d0a5a162c6b991cd0f8e05b4555873307760b941a580ef03e2181c7c8821a806b01e482f89ca80631d8420a4007800e00c416c8034807f28b44d14035803e062c01f8035004e071448a8027038a15d408481e5223900d6013818b003e00fc0e289150316007c01f81c508de00d483c80b7004e056c1dc81e306e20e9c139808e80fb01f4754408f867e01f61d18649047d00fe16c8027007e1f1c71c8336807f2bbc25a90a30f4d00c60c58031000e0afc237803506e201f404783a70b0a1ba480484ab007d01f6237865d038a1614390876c807f00fc03e8ad514b246b4508407d88de19744d08997156219241af8d0c807f0ee42ba84b3222a43ec3e387cb1c721bfc0fb846f0cba00fc4c68641208d00fe3248133055233fa018c0070316007c018803f05a609ea01fc02704f500c6003846f006a0dc40c5801f01b241e404780b7006223c409388f8806342544f14007800e0b6403e81450062009c2ba82bb14c900c645583c1004e15d40e0400780fa05140c5809900620dc40478575000e28b44e1400785a60dc40478031138a00fc003403187720b4c0498371011e273c16985210061024e05a85850dd2189469e8d4f0cf619f46ab8a6d1aa500fe1b8850d08d2028c04b8093007d001e0d583b90aea429c2c58d7301e603dc07c87c70f961ec40b68a6511720f6439986ff156a057c00390b90c2248340bc813701821a0c34283290cca0442018c46b0aea429c2c580f30f8a1f1c0d78e370e66033401881472221034e3e387330f8a38dc1d090b903e202dc0c4408f88d6056c83c80c901a603ec0c3808f03ad)))) (q (q (ReplayFast.packedGroup 6 0x2f407e80e5251e05fc7948220836b343460281b5196d088629d81a706d60942086c2250c820882072c199220601e4011819501c202f407e810d018e094202cc1fb04023a6c02c4011877e47ac0088ea480f7039406783bf01be01ec08c8079004602f404682518a760c941284271877e471c0bf420d811a00620fbc213041a07dc1074007800e114a05ec007017906b600381ac84df001c92b4269800e18da130c0071835097e0038956847f001c4904239800e245a119c0071189089600389368443001c497421f800e26e210ec0071519086e0038aae842f001c5664213800e2622107c00713f908360038a048417001c5274203800e259a0ffc00712fd074e00389408393001c48841c5800e295a0e1c00713c10706003894c8377001c50741b9800e27520d7c0071451066e00389b28323001c4ca418b800e24120c4c007135105ee0038a0682d7001c5684163800e2b1a054c0a9025649220a4c5310291057e036841282b3126c2784157800e27320a9c007073905262bc80d4807700ec6e28dc90da238a20a2cd451a961b340004137800e2af2099c269026604dc1b9842f1bc504de21d8c1c810f001c201405d8592008c03c81370a6615e42b5805d0b320644373840f207a021c79f837d07a20bca043c02300f204dc299805d032215ac2bc85990dce08bc11c84c5207a18941239027028e1ce40f383bb06de0a7414c8343010e05142928d3e828b185c3088a230a4a414209bc2d502bd042e0038a3e81ef06440e8806d03fe153459b4087878a28ca02dc56b007f008c81f80788047008c10c803f20d6042c1b6805a807f008c07b803f07560ef4813815302b215ac26d81e7045e15ec1238465010e3dd42b382b51d861332092c513013b41fc8fe403f804603dc8138159201a0b3c01f856b021607c4913865d109e2894092822f1f26189404e83d104c9049629b8f9903a61894132410b8592008a01fc03f01ed04062bb81e3042d03de07b84db000e0baa07bc023075648948044055800e29ba011c02300aa41ac53a80a780aa41ac011891f01fa41ac0539027028e403405b83ab20d640243738aa10a26394c09387ad14a6201c71a86dd0c822a62053c9f122e21d043dc8156814b144c83f405781720db202ac057000e015202bc02300ae001c01183ab20121ba416a836d153d023e0038a9e811b001c4b5405780ae016e003896b11ee05ac4904057800e2a340b589ee8047008c07e80070046015626d91e305d500d60039250804700fc011800705aa01544f388f713c209cc3fe89fd0ada00d453e4055800e0b5426d801900aa0baa00bc007002d01561cf83bb06de01544008e6880ab001c2bb81e31c6e1d9400f8c1b01ea083c0b682ab0ee209cc5374023804600fe8138035828e00d2011c00724a2008a01ac4c70a264142011c007126e39a428988070dfa0cd4482401f800e2a2200cc0071271005e1fc8a5680271a8c2664007802603dc0034013800e004c0e081630392007c0858a9c8027005c00c8023003e004c003891f136a25a452980a5214a1ccc3e3867116722d0c54e91d11529006600c8023803e004c48f89b51542448452980178592001a009c20b0046005c00f80a713e2004c2ba8007002e0b2c00f80a70576294a009c01f002e029c01a80a513e22a840098e3514a500d600f8017014e247a013c07f181d007e1e58017802e007c4a480238432001a00fc0170aea023c0a289688033001c1658018802f001c1648018800f001c00f83cb0046005c4a180072496007a011c007003e00640c4820c802f001c00f8017020208840a4897c802f001c00f81c1004e088403c40078046001c0c480168047001c0c48035004600fc2ba8484807f062492589688047001c0c480350046082c1e589b4804706241058942800f001c00b801905aa008a00bc0350801001e00b8007035e26b2003c03f002e2ca4855873f0e66143c003850f0372006409b856e807f005c1e088ee802f00fc00b818b04420f2c0dc801912c100fe01f8101006a066a01fc02700f200fc48d80190442143c1dc891f1ae605ec05c8922807f02944bb8961038a237a011c0231412015c0dc8019000e0154237803f004627ac4f889e3129212fc291858f0f921bf439787cb0dfe1f1c3d5876b029e0e6c17a81bb011a0d9c906852f05fe132418486d480af01540118057011e468c3e38e3911563f4c4c5405780aa00fc0118573097e27c48d1850f098e1f1c10187ab1316040417a894880ab009c13f803f097e008c0e187cb0dfe015404789ff0d520f744c586631c8e41e42a5854f21ed01564f882b913fd00fe47d80238046015c00381251276008c02b80070426001c02b83b90a1e35cc0bd89231046023c01f805b017223ba011c055043a086c54584bf031615d401181b9003225841978a188047062c25f85750b1a1f1c3999241135a38d40c580190046258202ac21d043e42ac17780550a1e06e210fcad3043b247c11081b900320f2c46f421b8aea086c10e818b15020ae4545421d838a2b4c564421b804e24d4110891e84272ca425f8e370f8a40b2080ce350031009e08080270031083611081b88417417c0e0420384ee4902088c111139507f67229013040506de39a872f036d07ce03481a083e3391480981fc8217042c44c41ef85be09cc11483572485) (q (ReplayFast.packedGroup 6 0x3f477c8ba90a1a027403c40d9a0722602046c08d074e0dc437383d3070e046406c8119011a41ac076859d17c6074455640d98dce2eb41d3837107a60e1c079802f23ae0b3c8de90990a66072406c909d07d501ee03d8a6480d301a48d08f870341066e0ef81a70179065e144813282b318242fe80e6826704cc22f802e80273d340ac8012830f0884017416f895e00ba0adc5dd1d8d023e046808e8297268c0dd820b02de097a09bc2b7126903ce642912e8107020c01740a388ba028c01740e788b6033e1f5802e81830304017405787ce00be017805712e5011e06580470532039c0f680ab0361015e02b8186805f04dc07980cf005e41042b48ab5157e190412840cf8296065c0ad80f305aa033c524419781e60bc4562415b832e0b6409b80f302b6066c0cb8057082226fa0cdc057137e0f545174197859e0b6409b80f3032e056c0cd80cf1435056e14180570af214cc886815a833703cc0cd80cf80a2033a0cdc057137e0e8448e8a7313da2a4c05d9171077209cc07a873f0e861d7438f8768832f04dc07983bf047a4224548891d212a29ca0a5c27f026d03ce07981370dce2ad40a58057137e297455f82d30d5224b20a5c05715aa26fa079c1370ad240fc017405780ae15b482f8137007e03cc09b805701fb091c77c853d0af20eec1d5877d204e15b40f3846505420fa480b819d01c20dac8b440f3801e27e402b8137019e15e406a85330a1a2a948138147076e25cc1b08173032e06f42a191df0e59015e09b903900ae2afa032c3692441015e09b8065201a02dc02b892d202a297436e83a310121d84166908c80cb015c55a86dd096e202437f90471465015e3208ab4806b04247db80fd223500be01789bf157600d44b9851d00ae2a540a5836700ca27e40ba873680cb00d44b98057152a0d9c01789bf02962aec28e8137056248da02bc057125a00bc4df8abb006a25cc28e813700ca27e491b816d21361cb40df8a3280cb015c496802f137e2aec01a89730a3a04dc0ba8a3301420da403f81bf0e561cb471b8733225644b410483b306ea2a9407990f905ca0dac55a8bf1210232aa02bc02f137e2aec01a8973059a29fc88189f91b32426c39f4035826e00bc4df8abb019e40cc4fc8057157e019449682d3059a297453f8e630c862b541dc88010c9e2ad471b80b70ad23edc01a913080cb04dc81989f900ae2afc3549121156a29741648a7f003a45c202bc2d505b20b3c52e892d173e29fa017c0cf1576019409b856b00ae008c16c82d3152a07c45198abf0c4a00bc52e4065826e15ac53e8147001e27e41938abb12e6066c4968abb12e627e40ba8147146602841b4807f24ee2fbc1dc8f0700ee01d45fe806517ed066e1668a3314fe0da47eb4187a3d226fa0a7c14f03a60544101414f829e05340cd415b81da0a7c63a40f787a22b12067c24315761aec55240b9817206b4169820c800b0b941dd800481730b4c19683a900ba008c0ad90791c8e02e41b88079019e153c2358187004a08dc0eb80f700ce49cc17487ef213d0ae60ab821b00320234162808e856305b439b428d874e0cf2143c22d0c8e0a3213fc533213108763738bac8313087c1228188802f005c10e427b851640943ad40b381660e62051c27b04fe028c1438c3c855b16b432d42ab8d623e42154c36706ca0702150c56908ca2b9a05ac0b50c86190450640b595921924508407b850601ec05a429f85060a7c47480bb13790a7e5bd88e885373bd465a429798e23bac60342918c860152128c2511aa50a2630f83010c490a1e13f8421189909fe13d80a3086e107c61f40a3887610e4051427b893237bc21e84271be109de2a68ce084e3113c31242519ebe356a11fc6c70473000411ac307147908c622a8ff2844b13c48e442218c4a04ca10ac53f1de9080614f83d683f7153c66c41e58a9e36020e4c5a915c106de835804f01790676265816682df052c0db9110806b03cc058401f803e05bc1678034830b07ac449926f030906660c8800f037105be0b7801e831b0b34167818b806a00620bfc3a120c60a3a005c2b1001505be1668018821b1fb486940b188ca15ec65580b1094d04262b4830f217903f67628fe9195503962dd87170469037e2d4921a818f15a482c407b84c602ec4e240118726032c18d400f81fa004400c82d9077e441400880fd001e01ec0e483a3021208940ce823f031a02f40c5835d244101ee008800f031a042405e819d01fa440c11f818b06ba0b54112810d0a52184c02cd01b0db9004607e805907560efc00785811d4a0ec4100855103f604640c68109017a471440a819d043608c404780112386042c03f82c90496469400f4059801e042407e805900df058c84a805480b3003c40a80fd022a007a008c1e7018e02bc181400fa20601e401180e524c244ec007817f075605bc2c18603002207ea007c0e5220601e401183bf0756003c3a580df03ca3a92007d10300f2008c71a80bd0432039407e800f0496498489d8059047e08e48b7818a80b30eac02c813b002209c40f2405981fa01ec947400f877e2adc1d583bf01ca016488180790046079c09a800f00de29f419c8551053905fe072910300f2008c1df83ab0e961df410a83ad1d49016610080590a964712072c3bf156e440c03c8023032a0664797910300f2008c0ca819901c2) (ReplayFast.packedGroup 6 0x20043da910313d601944b0903f150a395408084eb028e118453c80150519015601482cd14320b4c52383a30dbe29d403189ad0c860154540406380ca06da02ac0c30c9d009e16c8ef902523fe4010c029059a0b4c88d812f025211946c280151819007e5368fb680373bcc4be400785b2001c00c801b20720b5416780908037006c16c8007003215ec81c86e705aa0b3c11e910d08ca007c345812921ee110c748401f8ad2042482c84431955006e16c800700321b9c94282d9000e006481c86e705aa03b400d860b0d2a007c01380bd00aa008447583690499008605e8083014200840318c3108f230da031c47708f6311a010c0bd010602840108be708ea2f9202ac3490035009e34782d9000e00643738cb50b3a0a6c7e2853300c1008605080bd01062fa200fc0ed11fa23845d0890280370b5416c8007003240e407686e7003623f447089030186404400382d91206006481c88e105aa23f406182cf11fe09cc31c868b003e05fc0a680bc80370b6400380190dce006c34d82d52186007c05082cf196a167414d8fc51b0a44cc91b927f20ee008200fc2d9000e006437382d5196a167414d8fc5218614cc84e401b85b2001c49982d505b2001c48a868b05b2001c00c86e7037a19247134015990a05c41518e808007000c6724007800e2e2c0374007803e001c13982d500a9001e16a806f011e0bc40038015004e497c1b7801b160d009e003801b011e0bc403782d5004e021c92f82d500de007c047801b00c6001c16782d905e2023412780711d8a3f74135408d811a0d040e2408d873e029c046821e814f0ed40f74087803e018c1cf856d14fa39cc0a380b706ca0be417f90570389018e178826f0ada0eac0fe86af16e5009e00382cf001e092c01381e103122cb2013c2d500aa003c003801b011e0e7c00f82cf004e062410f83b505be0d5c81286f50eae1d6c3b3826d23ee046c0bc4027811e0e7c00d80bb05161d8c3809022800f006c00a808f073e007c16a81bb04e6001c10291e3033206bc0f080bb04f5001e00a82d5037606e400f80f50772078c139801b011e0e7c03782cf05b2001c1b7802703ce15b41d580a71ce601e480480e50d22018a003c2f1035e001c1ad92428037006c08540278376064405d81f523e1006e16a808f0452015200ac06f01a215b453e82d501a2023c0378147002a070412f8229003e0e7c73980b723ee42843af4015811e0054178811f0d5e15046a2401585b20344007808f05e20b3c251801506760b541d5806f0ada07f400f8087004e0f441e38e730efa038477f817b01ea2fac5898c99003613040d9864d0fd632941958e2e810f0aa40474027908606e4043802681a30b5406882bf03210346068808f0452023c16a825f05e214a40a540d1811e0e7c178801f00de0b5416c925f19ca03445fa923902c2053c658408d81760232068c12101a2064404681ba81a301fc12f81d3011b47dc8b690a480df05540a9801f05aa0b6403780ed011a03441e8820d16f61abc84a8c8d06ca082a068c15305aa023403782d901da08345bd80d082ab054c00f82d5011a42540dd415385aa02340378b7b0dce0b5416c923080df40e400f82d500dd02360b182d505b240e484c815323d202f4299808d00f201ec1fd8a9882a740e44e24091926624544778091123504162038330809f0e84841402985b20ac401440338c023c6a018c16f057100a602782d3003e0b640b58269220600c402a8163074609cc1dc81e3020a3aa401487f7021608cc10d828710024194019876504ea1dc433380a4820b1d844048ea8806305ac0d381f7041e084c0e18031101102960bc82e105c60bea027c04f05b205aa039c0a50dc1013e169829105a6015400f910304c2054c02782d304a2007c3718801220609bc139877105ba01cc405870102ae476c0ff4073874e1b8c404876120b602dc5e08227100e1eb41b8831b063a042c832815502ba051c331807307ca390426b8105098e085a039c465092620147e2807307b50ae615d8684809f013c0a942b182a61ba40284251874a0e8c4d1401783aa005c1e8859c848b06b449d41ed83da07ac081418d831a34a469f81f11a3506fe0df8289056234c20dfcd19037e345a0e7c0db1a6506360c68251056234520c6cd270406346205cc4e91d5d022e0de81ad13ad005e1b7801700320dc40a9401786e202e463c808b002e042c0c6801f226e0d02045c3710172005c08581cf031a007c89b824505724a3c007808b010e1abc79480f519590ae608c82b8802f02e41b8801718f225ba15fd153037500be219802e8577185401742b7886a00ba158c431005d0abe258802e854f12f4017429f885e00ba144c42d005d0a0e21c802e84ff146c0174263885200ba128c425005d090e211802e846f10840174221883e00ba104c41d005d080e20d802e83e3106401741c9882e00ba0e3c43b005d06fe21b802e837b185c01741ad8c2200ba05fc7a1017d01ee131807a834f003c0bd400586d600120d0c44f069104ae095849c81fb071c24040a7854e029a008c385002103ce2eb849081b710ac01740d9874a222c731409d8a4e00ba040c081005d025e06c80f3201a02f406d88df013a0c9c2b584bd005e2ea404b40f392a202f471a895b01b2190c157409d817a38d480680db204e051c2b5896d12b6))) (q (q (ReplayFast.packedGroup 6 0x60c00c8005020a0042009c0b924b60f32008c00705ca0e9c12380a5002219743908047169a021c73a8d848023029416480851b0a021a002c2e506d60e9c002802500250016002831f06d60e9c00c8051000e0b941dd8011033614dc05e913522ca49cc7af82ed01de06d48b382c90e4100461b583a704aa00441728041155a0a4c2508c1103d607b40f98b6b15e1004e07a801301090016172836b074e00140128036808f197439080e2806f004c05280370182422c7c1806b15e100de06780e6804b3a6489740139e2a021a002c01900ae0144012800705ca0eec1b583a7008e004c2a98593073211b40c180070266115c036800505b62c5c049400585922c5c0024013874e015c1b583bb05ca001c00c8025008e02cc1648183006e3abc91680051e0e3e0409d80f11f9603f40f4845b002648aa059c3a700ae0dac1dd82e5000e006401280470cba1c845a683990166298415680c481670b941d383bb07320dac06585ab055a03bc4068143050215ec05940f5800e060a065c2e5074e0eec1cc800706d63a0c062c80d05b5011e1cb839501960c74023865d0e4201ec5854047854a176c1004025800e0b941dd836b074e03a40769253246a011c012827905923bbc146831d015a06c40c1800522f643d42a88559048e2c5c22d8d8507be13fc15680c481cb079c1d383bb05ca06c414e80ab2291015e00c893320d602f42948019207224ec81381470ad6190436e88070f5a395426c89351752015a071c0e301ca37ec0e48e0a81cb0a241018df281c7379c6ec82371bbd038615382af1591036668b8bff0412349206bcbfb04863452068ce01039237aa067c1d10a790156053805517f60a246014055838e346c14f8054819b189404240c982661a640c340c3956219043218a54816702cc2b340bf833633dc09940bb8d32028a05bc6c700022d5411a402180422b3a058c26317fd029e02a8bfe805f00bc6f28e09053e313a017c02f1bc20a0c61c402f81b600bc6254091857a49fa014c0290ad20dac67d809100a1029600386248123164c3738625003d023e6918d3d039234ba00fc1bf003d021e5788f9f07bd021604280871a3607246944087851208dc68a402980520832042cd251a2e080c699401d8142021a00dc01b0592006c1678981003a256a00dc1ff017a006c5c589808037258400a88df017a07fc04b89430ad219d4042895b0036023c4a483b901ea024405b90bd1ff63a44058927f111e1cfc103816d1efe11948ae853102fa2df488c409183fe025c82a8942810b005446f81ff012e250c05d827305ed007600e82cd11bd00760ff80972242250a00dc97d003625242bb81ff012e250c16488df129207fc05e8961003a367200dc1ff1b9e04540ff92370036065405e823d130225846e780851df214f40ff80bd0ad20fb43a280b701c6049c4ad401b811e07fc05e83bf08ca15f48e29237012e250c2b481a506f204ec1c280cb196a006c3638b2707a205448c78968811f02f40ff8465246e07a42b48149048e09f2046c2af1471021e31280ce810744d401d407180022d8c36886cf1a7d016e08c805a8047008c03c40559a660adc68b404f98062ff411b8bfe806315ec35a8fe51db5008635d8ab0803f346c0e78d3e802b00c401080830c860e8c02a8273003e0b6416980150cba440c16680290dbe013c1e8807103c2398c58288b913fe2a644008227045608b41dc876520ca1dc43328667014a2a9c0c1825904ca04bc27a4071806200544e280210106190c038404f8c26389c3128bad00ca02f2018c0210106190c1d1805504e6007c8818029224620243b086ff20b6013c01880b7201a0e8c89188090dfe190c3b0905b1016411c1d7866313160f3405f89ca810700541698a6500421904041807180520eac8058131025a007c16c82d3002a1974166906d20ea0f241e8807104ca189478180f881070084320801f0c26440c01482d304a2268c891810d1012202c0b786ff0cfe198c4f183cd017e29aa00fc2d305b2005405a802100aa00a400f80830746416c05b900d147210544cc40838ec220247548a38803f0b4c509401585a60054509801505a6417c01485690042440c02a82d9059a09cc4ec899903c60ee458282f701b2089c05b82dd003e4a1477c8fb71ff63a4488d8129079e0f4428680df025e3eec22191330636075c0d68a25179e254200ac029002a4a12013c2ad01f50056014856907a20b6416682d3004e007c096813108ca446c65580151e0611f2013c027005101c60648029204e079c16682d3092a31f4091825280430b640108ac900aa00a403882730c920e8c75488090ec2013c14780b7201a273a038c2d90631018e6298e0d048637f2010c0290ad201c416c82cd05a64a1401b846507a2189452080210d42007c782806280e3440c0384073829a01ca038c08700e20f44014856905b20b34169857b08ca020c4bd894f1752041c312824700420fa4066801e810701c404383d123d200a42b48eaf0a1a417c16c82cd1392265c5d483690c4a091c0de808300b22e3c01082a1184e18e47828ec708fd021e16c898105b22824014905f00aa0b641dc89cf003a442a038d285005101be7e28cb480ab0b6416680551515018e06b817080ab00a402a8569059a0b4c523864314320e8c36f8a7500c626b486988070f5a) (ReplayFast.packedGroup 6 0x3fc408e407580ca02b4080808e80c702b47b480c0801b042c12181c71a510026023810709164084071800d0012089202ecd25016234ca019c03300c50126232806907860302014cf0501810076014808d003a00547d981cd0092478c03a8fb91e2e242402e80c280eb3ee41fa8f1700ba2422024c247003a063c046848d1fce01a40244029811a018c0608028809301242448f7f219a16b45d34029811a018c7d9823b0051018e7be8f2304823b4c04d8edd008e0c4202ec09117c500a60318d2b04c6301a00ec08d1f6600a427b80fb0132023400e802909ee01ac04c8015011a3ecc78f83d100ba001c03a80a681c7121c87740a78d5e091403140758d5e0a5a02ec1e9009a3ee467d832107060fc40534029811a01d402e802908ca08ea053c3bf074e4a22014c099011a00a43a5801c805302640468029003b0fd4810801c805302340e6807500ba3ecc00484651f7209041f985a9227e3d9c606802880eb02347d9804704820fd41f9823b00121d2c2d685a9039a1b247b383e30051017604c808d00ba1d2c24b405d811a091c0e6823f1f663ee456e8c0d00ea3d9c2da85a91dba3dfc2b3805d04cd02660468fb31f7212340248fe7050a12247bf85ad0b523b748998247014e2d4c7b6805d227e068c0e6802901323032014c2350051029e5a984ee811b005477280e709ee3e5c07384f71e463b7478a8f9f2182091c07180a7236e0234484410b980608dc5fe40fb821a03ec085824318a904367088df504c6312a085c23701f5035e06b81c9053e2ff2079c0f3033504260288465008e13c4083c01d01c601247bf85ad0b520c342664105817a01ac120410188a2320207ec06503b500a670080291c5103ee6ff81c7188103e66658cc90392331a050c6970141031e68f8d390512352a050d0ef019a0c2c00a83fd018e057c00880a0818f003c31290ef014d011602280c681eb17dc060405f81de00e404a801107fa01ac04080db0a06064c040805301b6115c04585110a0100e600883fd00d6020406d805f0a0500ae035803e803f01ac0c6401180d6020401580db003e00442268501168234aa00fc06b005603d400f402b8056005407c80171a0900ae015801501f234a4369808100d6005407c80b3007237e207cc04300da323a07ac62501e301ac34c805a802301ac00840c79a32349c0e48d30810718140414051818e0142077c21d00a101be0378050806300c402840eb8292014201ac03500a1039677b805081c70a8402840e183f6014206dc27700a103560f28050819f2eb402840cb879a0142064c38900a10316117805081870c4c02840c18252014205cccab00a102ce06a8050815b4a1402840a5a04e014204dd11b00a1025e7a880508127392c028408b8b3e0142043ce9100a102062bc805080ff1644028406b8a660142034c57b00a1019629b805080bb15f4028405b8b3a0142029c59700a1013e2c98050808f15a40284045808a34940f88d16808b088406d8d14807f3be40284029846e098c624402780a215ec35a82bd0251007685e805080273abc028401180260142007c0e1005224ca001c007007e04640078047204e016c04b8003002201e400e817501422fbc09d8483004d0076001804700b600440038097023201e413f803f001e04640508625011614f462640118006011c02d8007007e0464007801d0142189400881190142025c01f8bef02e6011471a80e117fd011608c80a1007e2b64813900d008a15ac0f3804f0cba03ac60280ad00a6030a027c0a10c4a300c56c8579004e165c5ff84ed05123db45fd402781421894027401d8232000c0239027013640342bc805b0ad6001c01f83ab15b2165c2b581e709ee13bc00e848904ad00460458c028007011c2b58ba9000641b40234003800e011c02d8027201a0a6403f805d052a0b2471a8097204e01142b5803f02320eac00781e707920f442c8800300220192001c11900f205dc3639193012647d422a800301023312008c24900222bc41688b6b02b1017671a9027201a01140078211027601a40d18eff0906060c008845a804f011c2b58eaf03ce003c1d58119007e011c80690270ad6016c02e806b004e0dac1e886af0676315a013c3bb000e424c2c8806504920b94013406b80ba016c00781a3023201e40238097204e4034022803f00fe1b1c035859107a205dc043809397e22fcc1b48306810f32cc8fa844b0d6901ae0238119000e0b6c1de856b00d6419a040c6c7199e097411c407fa0ea011a02ec0470ad62ea202dc05b008d00fe01f80478232011a01fc1190ad6017401f809680bb15ac0408ba900b901ae1e88cb480bb0174363811900f201fc183800080bb020403f81ab201a409c022856b02320eac00781e7077641d4298807900ba0f4c2c8806505ca09241568e8318fa0c72032c04502ce0c8c77f813f027a0d2c95983470ace39d414e86350e2d01760d5836b0d5e3bfc4ec817519a1014e2bc900d204e01142b581e70ace03940ce402982de038449d402580a20094014903e804b01442998ef9002a064c02981dd21d248cc845856b004a0eac75e405380a214cc77c8193002e076467b80c90b39014600a8047800e062a020cf5303ad00de05e800712760e940328908804b41ac02e40198e42014a002c0051fbe0046172836b074e3a2c1464005800e)) (q (ReplayFast.packedGroup 6 0x1c7af400d896e0002005c007139d000600a8001001a003c02b800a801f0054003800d126624ec32086dd100e1bf400080bd0a52247c19a8908801b005400680010036003c1b48908801b005449a80010036003447780a51c6a051c0928914801f001c00a8001003603ac04e893b035a093402c88ef0c8638d448a400d874a01ca005c03711dd0026000801a800b01a400780051eca011c004844300a500260008247001e0014004846500d2011c029800b0a7a3ee456d84f0801701b40064005801e01a40238745000a01b401e800b0896014a002c011001200145aa4011808e014400780690bf6174c6c78052801f0304000801100a203fc00740118002030405c80ad001200fc0088019002e2bac0094017815a030401f801700331a341384017808e3edc05c8001007e00440048017229a303200bc3d10159004e1e88c0c8023011c089815b1f6d003e05c80470e8a044c073400d888e010c005c001013d00260048d8500d22f32004c0b90e4a0302002c0510546021a000c025002200040328005002a00240058013039649840098625237a02140af860100dd002e0008065001206ac056800a8013011400080650022009403f8247001e005c004800d03960122006c02500220004032804500fe091c00780170012001400680291d8d0036012801100020194022807f048e003c00b800900820032004cfb900663d8c78a816500120e2c05b4017801e000403f8015000a019400880250026072c930801702be1194043860121ed005e0008065011e003e00880150002019401281ab001e002c00980910199004e3128054801706840808105001900160088005059a008a002c005015a0054023801300020194008802505920f44013801d006a037c79b800b02be0604209401380020194015400b808e0ef40008011074e0dc484482c923fe01fc23282e6800b0b34164802500020194007865d01da34d4633872116f62b240d68d39027234ca000c011004a002c00a80170046001402d83c9079e00fc00985510032003c00f82c901da043c08181850d8e00040108111224212b200fc00b004a004401780388033004c2a9803f00b60f3c1e48011001600540118017003200f40549249006202ac04b8ff10c02007a00cc03f00b60f3c008800b002e00b404b80931fe200646de402d8026154c2a8805b079e0f24008800b002e00ec08782bd056603941cc81651fe200b4027403b8076004c008800b002a009493f91bd005e012c07284571e0a022a025c00b00ce004c0088015002e00ec8de8025005e016c1e483cf0aa6045c0578409003f36f4168801e807700fc02d83c90022002c00a8017004a08640448095008600bc007804f031900e600580170022343c03891351f2100b608184c1028203f200cc025005a19742ff800b1af2004400b8039077a0ad436382ad0d86400c0cf8019169900e60088025101d00b600880250592203a00cc3c50169001601f80050022002c00a8935004a24ec36381370032144c164802f1c36184c48440058022002c00a8935004a24ec0118017007e0014289802d05922424309802f1b820d9448f402f9fe23c0c072402d8cba03b4390807b1925007e6de82ab1b75002e00880150046002c01f801f0026033c2a885530266028c1e8840b03be077409d804d044605a40d4846d0361007e00f8011007e002c1208132803f028c005c0db001600ac01282150025002e008802500561114062800b055a065a005c5fb004a316c008802d03ba01dc0ef813b001606a409a822301ba3dc402586af0002096c11a400b80b60f3c01681dd00ee004c2a9855100d200fc0ef813b01aa00940c186af03f205a4025800b1fa20a94012801f00f9002e0058e9c805b0f4402d402b804a1892008c011004a18940128011007200b4065401f90b202d2008c02f007600ac00883fd003d00ae015805f190100ee01d804586e203da01dc06b007e01ac05f802f80d6017c926402d8c4a3afc2eb80c8804b03bc017802d00b6009400b80ba804b00b40178025008a005c01d404580b601847b48096807700940168133007e0902017c02d00760094022802f0266020c0af402f9fe21a640174045808a00ee02e8063005a009401d8e7d01e500ee051804307ee1784156803a80c701740318015008645e405c4063805a017405180f51e9d0176016803f004a0902027c13306a636f2022c02d00890096040806b0166013c077823b069201ac01283f30a220512027c0ef00d603c4099818d07fa0042016c04f00d600540118065035600b403a804906920036006805c8093018c05c80c1001a34cc0588e88805b091c034802d020a00240568b3f15ae071c5a38cc1009100b602a8ec100c200b40568f69009100b602a806901d22f8c499802d01421a1c07084a680eb035c06c404f80d600540118065048e01d402780790132057c0368165011a1d1401e8f6e813301e403a86910181023e0318084811b01b47f4816502121d1404d8655025501e6035801500ca023404780790123057c89a8d3880f301ac03c81cb01a5023e080807500ca023a046c10100ea0194046808f9f7a08c4042408d820201940358015011a023c89a8f270109023e03580650396023408080d100f203e42728d2a811b04040af8ff1226a031a03ac1d500ca01ac03a8fbd02be) (ReplayFast.packedGroup 1 0x40048003000e00144cc4007938a00343208d39000e34d2004c0030002002a001d1e9001100060018000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25740 : (runProg 6 (evenMask 217) (s25740,get4 s25740 0) p25740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h88 h96 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),Z5299,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1787 u39 39),(R (R Z6786 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z7794 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z159,Z4318,Z159,Z159⟩,⟨Z1091,(R (R Z5558 u63 63) u127 127),Z1091,Z1091⟩,⟨(R Z1948 u46 46),Z6954,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z328,(R Z4789 u84 84),Z328,Z328⟩,⟨Z1335,Z6060,Z1335,Z1335⟩,⟨Z2236,(R (R Z7421 u16 16) u80 80),Z2236,Z2236⟩,Z3337⟩,⟨⟨Z538,(R (R Z5053 u63 63) u127 127),Z538,Z538⟩,⟨(R u93 Z1485 93),Z6432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z7525,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R Z6815 u58 58),Z1824,Z1824⟩,⟨(R Z2677 u84 84),(R Z7826 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),Z4498,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1137 88),(R (R Z5649 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7073 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,Z4844,Z366,Z366⟩,⟨Z1357,(R (R Z6176 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z7451 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3399⟩,⟨⟨Z560,Z5098,Z560,Z560⟩,⟨(R u29 Z1508 29),Z6548,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z7583,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R (R Z5414 u63 63) u84 84) u127 127),Z934,Z934⟩,⟨Z1840,(R Z6855 u64 64),Z1840,Z1840⟩,(R u62 Z2748 62)⟩,⟨⟨Z264,(R (R Z4691 u63 63) u127 127),Z264,Z264⟩,⟨Z1187,Z5802,Z1187,Z1187⟩,⟨(R Z2053 u39 39),Z7209,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3045⟩,⟨⟨(R u65 Z446 65),Z4916,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1400,Z1400⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7469 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3463⟩,⟨⟨(R Z591 u16 16),Z5159,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1590 93),(R Z6624 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z7712,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4194,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,Z5476,Z998,Z998⟩,⟨Z1871,(R (R Z6933 u16 16) u80 80),Z1871,Z1871⟩,(R Z2786 u126 126)⟩,⟨⟨Z291,(R Z4752 u84 84),Z291,Z291⟩,⟨(R u29 Z1266 29),Z5986,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2198,(R (R Z7401 u16 16) u80 80),Z2198,Z2198⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z506,(R (R Z4978 u63 63) u127 127),Z506,Z506⟩,⟨(R u60 Z1423 60),Z6350,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),Z7491,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5217,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6712 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R (R Z5309 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1797 103),(R (R Z6791 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R (R Z7802 u64 64) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z165,Z4336,Z165,Z165⟩,⟨Z1114,(R (R Z5580 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1957,(R Z6963 u104 104),Z1957,Z1957⟩,Z2868⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1344,Z6080,Z1344,Z1344⟩,⟨Z2240,(R (R Z7437 u16 16) u80 80),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z543,Z5068,Z543,Z543⟩,⟨(R u93 Z1490 93),Z6496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z7537,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4048 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R Z5358 u84 84),Z894,Z894⟩,⟨Z1828,Z6834,Z1828,Z1828⟩,⟨Z2681,(R Z7840 u58 58),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z4555,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z5693,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4863,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1362,(R (R Z6236 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z7455 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3427⟩,⟨⟨Z564,Z5110,Z564,Z564⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6564,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2506 113),(R Z7589 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z959,Z5433,Z959,Z959⟩,⟨Z1852,(R Z6861 u104 104),Z1852,Z1852⟩,(R u62 Z2754 62)⟩,⟨⟨Z275,(R (R Z4708 u63 63) u127 127),Z275,Z275⟩,⟨(R u96 (R u88 Z1229 88) 96),(R (R Z5813 u63 63) u127 127),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z7298 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u42 Z466 42),(R (R Z4936 u63 63) u127 127),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1406,(R (R Z6328 u16 16) u80 80),Z1406,Z1406⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z599,Z5179,Z599,Z599⟩,⟨(R u96 (R u88 Z1641 88) 96),(R Z6650 u64 64),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u49 Z2525 49),(R Z7720 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4215,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5495,Z1005,Z1005⟩,⟨(R u109 Z1906 109),(R (R Z6939 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z295,Z4758,Z295,Z295⟩,⟨(R u93 Z1287 93),(R Z6000 u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R (R Z7405 u16 16) u80 80),Z2211,Z2211⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z4990 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1433 60),Z6366,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z7496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5231,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,Z6726,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z7762 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z767,(R Z5323 u84 84),Z767,Z767⟩,⟨(R u103 Z1810 103),Z6799,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2645 60),(R (R Z7807 u64 64) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z176,(R (R Z4368 u63 63) u127 127),Z176,Z176⟩,⟨Z1120,Z5608,Z1120,Z1120⟩,⟨(R Z1971 u104 104),(R (R Z7015 u64 64) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u88 Z2875 88)⟩,⟨⟨(R u103 Z344 103),Z4808,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,(R (R Z6110 u16 16) u80 80),Z1348,Z1348⟩,⟨(R u42 Z2244 42),(R (R Z7442 u16 16) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3375⟩,⟨⟨Z547,(R Z5079 u84 84),Z547,Z547⟩,⟨(R u93 Z1494 93),Z6512,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R Z7549 u58 58),Z2467,Z2467⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,(R Z5378 u84 84),Z906,Z906⟩,⟨Z1832,(R Z6840 u104 104),Z1832,Z1832⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4588 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),(R (R Z5704 u63 63) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2043,(R (R Z7188 u16 16) u80 80),Z2043,Z2043⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u88 Z391 88),Z4872,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1375,(R (R Z6300 u16 16) u80 80),Z1375,Z1375⟩,⟨Z2273,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2273,Z2273⟩,Z3451⟩,⟨⟨Z573,Z5121,Z573,Z573⟩,⟨(R u93 Z1534 93),Z6580,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z7618,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3713⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨(R Z984 u84 84),Z5439,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,Z2772⟩,⟨⟨Z282,Z4733,Z282,Z282⟩,⟨(R u88 Z1237 88),(R (R Z5865 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R Z7304 u16 16) u58 58) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u42 Z478 42),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1410,(R (R Z6336 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3500⟩,⟨⟨Z606,(R Z5198 u84 84),Z606,Z606⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6664 u58 58),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2532 49),(R (R Z7731 u58 58) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4251 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),(R (R Z5505 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1925,(R (R (R Z6943 u16 16) u58 58) u80 80),Z1925,Z1925⟩,(R u103 Z2823 103)⟩,⟨⟨Z299,Z4769,Z299,Z299⟩,⟨Z1307,Z6016,Z1307,Z1307⟩,⟨Z2220,(R (R Z7409 u16 16) u80 80),Z2220,Z2220⟩,Z3320⟩,⟨⟨Z516,Z5016,Z516,Z516⟩,⟨(R u96 Z1451 96),Z6388,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2382,Z7515,Z2382,Z2382⟩,Z3589⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5246 u63 63) u127 127),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1757,Z6768,Z1757,Z1757⟩,⟨(R u49 Z2589 49),(R Z7770 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R (R Z5339 u63 63) u84 84) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,(R Z6805 u64 64),Z1820,Z1820⟩,⟨Z2651,(R Z7820 u58 58),Z2651,Z2651⟩⟩,⟨⟨(R Z188 u84 84),Z4398,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1133 88),(R (R Z5624 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1976 u104 104),(R (R Z7053 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u88 Z2884 88)⟩,⟨⟨Z353,Z4822,Z353,Z353⟩,⟨Z1353,Z6132,Z1353,Z1353⟩,⟨Z2249,(R (R Z7446 u16 16) u80 80),Z2249,Z2249⟩,Z3385⟩,⟨⟨Z555,(R (R (R Z5087 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨(R u93 Z1499 93),(R Z6532 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2484 u80 80),(R Z7560 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4117 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5389 u63 63) u84 84) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1836,(R Z6847 u64 64),Z1836,Z1836⟩,Z2734⟩,⟨⟨Z255,(R (R Z4617 u63 63) u127 127),Z255,Z255⟩,⟨(R u88 Z1180 88),Z5775,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2047,(R (R Z7200 u16 16) u80 80),Z2047,Z2047⟩,(R u60 Z3003 60)⟩,⟨⟨Z429,(R (R Z4897 u63 63) u127 127),Z429,Z429⟩,⟨Z1389,(R (R Z6312 u16 16) u80 80),Z1389,Z1389⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3456⟩,⟨⟨Z581,Z5133,Z581,Z581⟩,⟨(R u29 Z1567 29),(R Z6604 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R Z7706 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4176,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z991,Z5450,Z991,Z991⟩,⟨(R Z1866 u104 104),(R (R Z6886 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2782 u126 126)⟩,⟨⟨Z287,Z4738,Z287,Z287⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R Z5972 u16 16) u80 80),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7314,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z496,Z4962,Z496,Z496⟩,⟨Z1416,(R (R Z6342 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u109 Z2320 109),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3512⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6688 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z7736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4258 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6949,Z1940,Z1940⟩,Z2843⟩,⟨⟨Z317,Z4780,Z317,Z317⟩,⟨Z1328,Z6036,Z1328,Z1328⟩,⟨Z2225,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2225,Z2225⟩,Z3327⟩,⟨⟨Z524,Z5042,Z524,Z524⟩,⟨(R u29 Z1473 29),Z6408,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z7520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3595⟩,⟨⟨Z715,(R (R Z5276 u63 63) u127 127),Z715,Z715⟩,⟨(R Z1762 u106 106),(R (R Z6782 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7779 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z722,(R (R Z5302 u63 63) u127 127),Z722,Z722⟩,⟨(R Z1788 u39 39),(R (R Z6787 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7797 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z161,Z4322,Z161,Z161⟩,⟨Z1095,Z5573,Z1095,Z1095⟩,⟨(R Z1949 u46 46),Z6955,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z329,(R Z4790 u84 84),Z329,Z329⟩,⟨Z1336,Z6064,Z1336,Z1336⟩,⟨Z2237,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2237,Z2237⟩,Z3339⟩,⟨⟨Z539,Z5058,Z539,Z539⟩,⟨(R u93 Z1486 93),Z6436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7532,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4045 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5348 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R Z6817 u64 64),Z1825,Z1825⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7830 u58 58),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4510 u63 63) u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1140,Z5663,Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4848 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1358,Z6208,Z1358,Z1358⟩,⟨(R u42 Z2255 42),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3408⟩,⟨⟨Z561,(R (R Z5101 u63 63) u127 127),Z561,Z561⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6552,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2494 49),(R Z7585 u58 58),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4126 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z5425,Z936,Z936⟩,⟨Z1846,(R Z6856 u104 104),Z1846,Z1846⟩,(R u62 Z2749 62)⟩,⟨⟨Z267,(R (R Z4692 u63 63) u127 127),Z267,Z267⟩,⟨Z1190,(R (R Z5806 u63 63) u127 127),Z1190,Z1190⟩,⟨(R Z2055 u39 39),(R (R Z7293 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z4920 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z6322 u16 16) u80 80),Z1401,Z1401⟩,⟨(R u45 Z2302 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3464⟩,⟨⟨Z593,Z5161,Z593,Z593⟩,⟨(R u93 Z1591 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z7714,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4198,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,Z5477,Z999,Z999⟩,⟨(R u45 Z1879 45),(R (R Z6935 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2787⟩,⟨⟨Z292,Z4753,Z292,Z292⟩,⟨(R u29 Z1267 29),Z5988,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2199,(R (R Z7402 u16 16) u80 80),Z2199,Z2199⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z507 u106 106),Z4981,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1427,Z6352,Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z7492,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5221 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z7748,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R Z5314 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1798 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z7803 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z166,Z4354,Z166,Z166⟩,⟨(R Z1116 u24 24),(R (R Z5583 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,Z6985,Z1967,Z1967⟩,(R u88 Z2870 88)⟩,⟨⟨(R u103 Z336 103),Z4799,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1345,Z6084,Z1345,Z1345⟩,⟨Z2241,(R (R Z7438 u16 16) u80 80),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z544,(R (R Z5072 u63 63) u127 127),Z544,Z544⟩,⟨(R u93 Z1491 93),(R Z6504 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z7538 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4050,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R (R (R Z5362 u63 63) u84 84) u127 127),Z895,Z895⟩,⟨Z1829,(R Z6836 u58 58),Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R (R Z7841 u58 58) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4567,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R (R Z5697 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2029 103),Z7088,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z380,Z4864,Z380,Z380⟩,⟨Z1365,(R (R Z6296 u16 16) u80 80),Z1365,Z1365⟩,⟨(R u60 Z2259 60),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3432⟩,⟨⟨Z565,Z5111,Z565,Z565⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6568 u64 64),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2507 113),(R Z7606 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,Z5434,Z960,Z960⟩,⟨Z1853,(R (R Z6862 u64 64) u104 104),Z1853,Z1853⟩,Z2757⟩,⟨⟨Z276,(R (R Z4718 u63 63) u127 127),Z276,Z276⟩,⟨(R u88 Z1231 88),Z5853,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z471,(R Z4942 u84 84),Z471,Z471⟩,⟨Z1407,(R (R Z6329 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩,⟨⟨Z600,(R (R Z5182 u63 63) u127 127),Z600,Z600⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6652 u64 64),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2526 49),(R Z7722 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4219,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R (R Z5498 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2810 u39 39)⟩,⟨⟨Z296,Z4759,Z296,Z296⟩,⟨(R u93 Z1292 93),Z6006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R (R Z7406 u16 16) u80 80),Z2212,Z2212⟩,Z3317⟩,⟨⟨(R Z511 u106 106),Z4997,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u96 Z1440 96),Z6368,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2359 109),(R Z7498 u58 58),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5234 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1750,(R (R Z6733 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R Z7766 u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R (R Z5326 u63 63) u84 84) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,Z6800,Z1815,Z1815⟩,⟨(R u60 Z2646 60),(R (R Z7809 u58 58) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z178,Z4370,Z178,Z178⟩,⟨(R u88 Z1122 88),Z5611,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1972 u104 104),Z7017,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2877⟩,⟨⟨(R u103 Z345 103),Z4809,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,(R (R Z6112 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3378⟩,⟨⟨Z548,(R Z5082 u84 84),Z548,Z548⟩,⟨(R u93 Z1495 93),Z6516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,Z7550,Z2473,Z2473⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,(R (R (R Z5381 u63 63) u84 84) u127 127),Z907,Z907⟩,⟨Z1833,Z6841,Z1833,Z1833⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z239 65),Z4606,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),Z5757,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2044,(R (R Z7191 u16 16) u80 80),Z2044,Z2044⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4875 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,(R (R Z6306 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2275,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2275,Z2275⟩,Z3452⟩,⟨⟨Z574,Z5122,Z574,Z574⟩,⟨Z1553,Z6584,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z7622 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4155,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z985 u84 84),(R (R Z5442 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1860,(R Z6871 u58 58),Z1860,Z1860⟩,Z2773⟩,⟨⟨Z284,(R Z4735 u84 84),Z284,Z284⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5956,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z7305 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R u60 Z3072 60)⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨Z1411,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩,⟨⟨Z607,(R Z5202 u84 84),Z607,Z607⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6672 u64 64),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2549 113),(R Z7733 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4252 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5511,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R (R Z6944 u16 16) u80 80),Z1930,Z1930⟩,(R Z2835 u127 127)⟩,⟨⟨Z300,Z4770,Z300,Z300⟩,⟨Z1309,(R Z6020 u58 58),Z1309,Z1309⟩,⟨Z2222,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2222,Z2222⟩,Z3321⟩,⟨⟨Z518,(R (R Z5020 u63 63) u127 127),Z518,Z518⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6389 u58 58),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z7516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5254,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1759 u106 106),Z6777,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2590 49),(R Z7771 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,⟨Z2666,Z7821,Z2666,Z2666⟩⟩,⟨⟨Z189,Z4402,Z189,Z189⟩,⟨(R u88 Z1134 88),Z5638,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2016 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2887 u104 104)⟩,⟨⟨Z354,(R (R Z4825 u63 63) u127 127),Z354,Z354⟩,⟨Z1354,Z6148,Z1354,Z1354⟩,⟨Z2251,(R (R Z7447 u16 16) u80 80),Z2251,Z2251⟩,Z3392⟩,⟨⟨Z556,Z5088,Z556,Z556⟩,⟨(R u29 Z1505 29),Z6536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7580 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4119 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z931 u84 84),(R Z5403 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1837,(R Z6848 u104 104),Z1837,Z1837⟩,Z2737⟩,⟨⟨Z261,(R (R Z4618 u63 63) u127 127),Z261,Z261⟩,⟨(R u88 Z1181 88),(R (R Z5778 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2048,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2048,Z2048⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4900 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z6314 u16 16) u80 80),Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3458⟩,⟨⟨Z585,(R (R Z5137 u63 63) u127 127),Z585,Z585⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6608 u104 104),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2515 113),(R (R Z7709 u58 58) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4187 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z992,(R (R Z5453 u63 63) u127 127),Z992,Z992⟩,⟨(R Z1867 u104 104),Z6903,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2783⟩,⟨⟨Z288,Z4745,Z288,Z288⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5974,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2189,Z7318,Z2189,Z2189⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z497,(R (R Z4965 u63 63) u127 127),Z497,Z497⟩,⟨(R u60 Z1417 60),(R (R Z6344 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3527⟩,⟨⟨(R Z614 u80 80),Z5208,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6692 u58 58),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7741 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4280 u84 84),Z139,Z139⟩,⟨(R u93 Z1077 93),Z5542,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6950,Z1943,Z1943⟩,Z2846⟩,⟨⟨(R Z322 u39 39),(R (R Z4783 u63 63) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1329 u58 58),(R (R Z6042 u16 16) u80 80),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2229,(R (R Z7416 u16 16) u80 80),Z2229,Z2229⟩,Z3331⟩,⟨⟨Z531,Z5043,Z531,Z531⟩,⟨(R u29 Z1477 29),Z6412,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7521 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3613⟩,⟨⟨(R Z718 u80 80),Z5279,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1763 u106 106),(R (R Z6783 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2604 113),Z7782,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,Z5303,Z724,Z724⟩,⟨Z1789,(R (R Z6788 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z7800 u58 58) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z163,Z4331,Z163,Z163⟩,⟨Z1102,(R (R Z5576 u63 63) u127 127),Z1102,Z1102⟩,⟨(R Z1950 u46 46),(R Z6956 u58 58),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u103 Z330 103),(R Z4794 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1341,Z6068,Z1341,Z1341⟩,⟨Z2238,(R (R Z7435 u16 16) u80 80),Z2238,Z2238⟩,Z3351⟩,⟨⟨Z541,Z5063,Z541,Z541⟩,⟨(R u93 Z1488 93),(R Z6440 u58 58),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z7533,Z2435,Z2435⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4046 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z6832,Z1826,Z1826⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7831 u58 58) u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z194,(R (R Z4511 u63 63) u127 127),Z194,Z194⟩,⟨Z1146,(R (R Z5671 u63 63) u127 127),Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7075 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4859,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,(R Z6224 u58 58),Z1359,Z1359⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3422⟩,⟨⟨Z562,Z5103,Z562,Z562⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6556,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2497 49),Z7586,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5427,Z941,Z941⟩,⟨Z1847,(R Z6857 u104 104),Z1847,Z1847⟩,Z2750⟩,⟨⟨Z269,(R (R Z4705 u63 63) u127 127),Z269,Z269⟩,⟨Z1192,Z5807,Z1192,Z1192⟩,⟨Z2083,(R (R Z7294 u16 16) u80 80),Z2083,Z2083⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z455,Z4923,Z455,Z455⟩,⟨Z1403,(R (R Z6324 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3467⟩,⟨⟨Z594,(R (R Z5164 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1593 93),Z6632,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z7715 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4206,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,(R (R Z5480 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2791⟩,⟨⟨Z293,Z4754,Z293,Z293⟩,⟨(R u93 Z1281 93),Z5992,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2209,Z2209⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R Z508 u106 106),Z4985,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1428 60),Z6358,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2326 109),Z7494,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5229,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1712,Z6721,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z7753 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z5318 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1808 103),Z6793,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2633 60),(R (R Z7805 u58 58) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z167,Z4355,Z167,Z167⟩,⟨(R Z1117 u24 24),Z5593,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1968,(R Z6989 u58 58),Z1968,Z1968⟩,Z2871⟩,⟨⟨(R u103 Z341 103),Z4803,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1346,(R Z6092 u58 58),Z1346,Z1346⟩,⟨Z2242,(R (R Z7439 u16 16) u80 80),Z2242,Z2242⟩,Z3372⟩,⟨⟨Z545,(R Z5073 u84 84),Z545,Z545⟩,⟨(R u93 Z1492 93),Z6508,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7546,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4051,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z896,(R Z5373 u84 84),Z896,Z896⟩,⟨Z1830,(R Z6838 u64 64),Z1830,Z1830⟩,⟨(R Z2705 u61 61),(R (R Z7852 u58 58) u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z227 65),Z4575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1170 u24 24),Z5698,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2041,(R Z7104 u58 58),Z2041,Z2041⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u88 Z382 88),(R (R Z4867 u63 63) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1368,(R (R Z6297 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u60 Z2261 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3433⟩,⟨⟨Z567,(R (R Z5114 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1531 93),(R Z6572 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z962,Z5437,Z962,Z962⟩,⟨Z1854,Z6863,Z1854,Z1854⟩,Z2763⟩,⟨⟨Z277,(R (R Z4719 u63 63) u127 127),Z277,Z277⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z5856 u63 63) u127 127),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R Z2133 u106 106),(R (R Z7300 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u42 Z472 42),(R Z4947 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1408,(R (R Z6330 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨Z601,(R (R Z5186 u63 63) u127 127),Z601,Z601⟩,⟨(R u96 Z1645 96),Z6656,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2528 49),(R Z7724 u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4239,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1010 u24 24),Z5499,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨Z297,Z4764,Z297,Z297⟩,⟨(R u93 Z1293 93),Z6008,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R (R Z7407 u16 16) u80 80),Z2217,Z2217⟩,Z3318⟩,⟨⟨Z512,(R (R Z5001 u63 63) u127 127),Z512,Z512⟩,⟨Z1442,Z6378,Z1442,Z1442⟩,⟨(R u109 Z2364 109),(R Z7500 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5237,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,(R (R Z6749 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R (R Z7767 u58 58) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R Z5330 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,Z6801,Z1818,Z1818⟩,⟨Z2647,(R (R Z7811 u64 64) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z182,Z4374,Z182,Z182⟩,⟨(R u88 Z1124 88),(R (R Z5616 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1973 u104 104),(R Z7030 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u103 Z346 103),(R (R Z4812 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z6120,Z1350,Z1350⟩,⟨(R u42 Z2246 42),(R (R Z7444 u16 16) u80 80),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3382⟩,⟨⟨Z550,(R Z5083 u84 84),Z550,Z550⟩,⟨(R u93 Z1497 93),Z6520,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u104 104),Z7552,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5385 u84 84),Z908,Z908⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,(R u113 Z2726 113)⟩,⟨⟨Z244,Z4607,Z244,Z244⟩,⟨(R u88 Z1178 88),(R (R Z5760 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2045,(R (R Z7195 u16 16) u80 80),Z2045,Z2045⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z406,(R (R Z4893 u63 63) u127 127),Z406,Z406⟩,⟨Z1383,(R (R Z6308 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2277,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2277,Z2277⟩,Z3454⟩,⟨⟨Z579,(R (R Z5126 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1564 29),Z6588,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7690,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u84 84),Z5445,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1864,(R Z6873 u64 64),Z1864,Z1864⟩,Z2776⟩,⟨⟨Z285,Z4736,Z285,Z285⟩,⟨(R u96 (R u88 Z1242 88) 96),Z5960,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z488,Z4960,Z488,Z488⟩,⟨Z1413,(R (R (R Z6340 u16 16) u58 58) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩,⟨⟨Z611,(R Z5203 u84 84),Z611,Z611⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6676,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z7734,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1936,Z1936⟩,Z2840⟩,⟨⟨Z308,Z4775,Z308,Z308⟩,⟨Z1310,(R Z6028 u64 64),Z1310,Z1310⟩,⟨Z2223,(R (R Z7412 u16 16) u80 80),Z2223,Z2223⟩,Z3323⟩,⟨⟨Z519,Z5023,Z519,Z519⟩,⟨(R u29 Z1468 29),(R Z6392 u58 58),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z7517,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3593⟩,⟨⟨(R Z696 u46 46),(R (R Z5257 u63 63) u127 127),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1760 u106 106),(R (R Z6779 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z7775 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z6811,Z1822,Z1822⟩,⟨(R Z2675 u124 124),(R Z7822 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4418 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1135 88),(R (R Z5642 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2021 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2893⟩,⟨⟨Z357,Z4828,Z357,Z357⟩,⟨Z1355,Z6152,Z1355,Z1355⟩,⟨(R u60 Z2252 60),(R (R Z7448 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3393⟩,⟨⟨Z557,Z5089,Z557,Z557⟩,⟨(R u29 Z1506 29),(R Z6540 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7581,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4120 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,Z2738⟩,⟨⟨Z262,(R (R Z4619 u63 63) u127 127),Z262,Z262⟩,⟨(R u88 Z1184 88),(R (R Z5782 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2049,Z7205,Z2049,Z2049⟩,(R Z3025 u63 63)⟩,⟨⟨(R u65 Z440 65),Z4906,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z6316 u16 16) u80 80),Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3460⟩,⟨⟨(R Z588 u16 16),Z5148,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6612 u104 104),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2516 113),(R Z7710 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4188 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z993,(R (R Z5472 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1869 u104 104),Z6918,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2784 u126 126)⟩,⟨⟨Z289,Z4747,Z289,Z289⟩,⟨Z1254,Z5978,Z1254,Z1254⟩,⟨Z2191,(R (R Z7398 u16 16) u80 80),Z2191,Z2191⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨Z1421,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3528⟩,⟨⟨(R Z616 u80 80),Z5213,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6704 u58 58),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7742 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R (R Z4310 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨(R u93 Z1082 93),Z5545,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u46 46),Z6952,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2852⟩,⟨⟨(R Z323 u39 39),(R Z4784 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1330 u58 58),(R (R Z6044 u16 16) u80 80),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2232,(R (R Z7417 u16 16) u80 80),Z2232,Z2232⟩,Z3333⟩,⟨⟨Z533,(R (R Z5046 u63 63) u127 127),Z533,Z533⟩,⟨(R (R u29 Z1483 29) u61 61),Z6426,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),Z7522,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩,⟨⟨(R Z719 u80 80),Z5280,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,(R (R Z6784 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z7784 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z745 u16 16),(R (R Z5306 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1796 103),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),(R Z7801 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z164,Z4334,Z164,Z164⟩,⟨Z1113,Z5577,Z1113,Z1113⟩,⟨Z1956,(R Z6958 u64 64),Z1956,Z1956⟩,Z2867⟩,⟨⟨(R u103 Z333 103),(R Z4795 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,(R Z6072 u104 104),Z1342,Z1342⟩,⟨Z2239,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2239,Z2239⟩,Z3352⟩,⟨⟨Z542,Z5067,Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z6448 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7536 u58 58),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3639⟩⟩,⟨⟨⟨Z35,(R (R Z4047 u63 63) u127 127),Z35,Z35⟩,⟨Z883,(R Z5353 u84 84),Z883,Z883⟩,⟨Z1827,Z6833,Z1827,Z1827⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7836 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4512 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z5679 u63 63) u127 127),Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7080 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4862,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z6228,Z1360,Z1360⟩,⟨(R u42 Z2257 42),(R (R Z7454 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3424⟩,⟨⟨Z563,Z5109,Z563,Z563⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6560 u58 58),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2505 49),(R Z7587 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4132,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,(R (R Z5430 u63 63) u127 127),Z957,Z957⟩,⟨Z1848,(R Z6858 u104 104),Z1848,Z1848⟩,(R u62 Z2752 62)⟩,⟨⟨Z270,(R (R Z4707 u63 63) u127 127),Z270,Z270⟩,⟨Z1193,(R (R Z5810 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7297 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨Z1404,(R (R Z6326 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u45 Z2305 45),(R (R Z7472 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3488⟩,⟨⟨Z595,Z5178,Z595,Z595⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6644 u58 58),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2523 49),Z7718,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4213,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5494,Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2794⟩,⟨⟨Z294,Z4755,Z294,Z294⟩,⟨(R u93 Z1286 93),Z5996,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,(R (R Z7404 u16 16) u80 80),Z2210,Z2210⟩,(R u96 Z3310 96)⟩,⟨⟨(R Z509 u106 106),Z4986,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1429 60),Z6360,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2328 109),Z7495,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3538⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5230,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u42 Z1723 42),(R Z6723 u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2576 49),Z7754,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z750,(R Z5322 u84 84),Z750,Z750⟩,⟨(R u103 Z1809 103),Z6795,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2637 60),(R Z7806 u104 104),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z172,(R (R Z4366 u63 63) u127 127),Z172,Z172⟩,⟨(R Z1119 u24 24),(R (R Z5597 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R Z7010 u104 104),Z1969,Z1969⟩,(R u88 Z2873 88)⟩,⟨⟨(R u103 Z342 103),Z4804,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z6096,Z1347,Z1347⟩,⟨(R u42 Z2243 42),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3373⟩,⟨⟨Z546,(R Z5074 u84 84),Z546,Z546⟩,⟨(R u93 Z1493 93),Z6510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z7548,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z5376 u84 84),Z904,Z904⟩,⟨Z1831,Z6839,Z1831,Z1831⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4587 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R (R Z5701 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2042,(R Z7106 u64 64),Z2042,Z2042⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u88 Z385 88),Z4871,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1369,(R (R Z6298 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u60 Z2262 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3434⟩,⟨⟨Z568,Z5118,Z568,Z568⟩,⟨(R u93 Z1532 93),Z6576,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z7612,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u84 84),Z5438,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1858,(R Z6868 u64 64),Z1858,Z1858⟩,Z2764⟩,⟨⟨Z281,(R (R Z4720 u63 63) u127 127),Z281,Z281⟩,⟨(R u96 (R u88 Z1236 88) 96),(R (R Z5859 u63 63) u127 127),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R u42 Z2151 42),(R (R Z7301 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u42 Z475 42),(R Z4948 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1409,(R (R Z6332 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨Z605,(R (R Z5189 u63 63) u127 127),Z605,Z605⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6660,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2529 49),(R Z7730 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4250 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),(R (R Z5502 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1924,(R (R Z6942 u16 16) u80 80),Z1924,Z1924⟩,(R u103 Z2819 103)⟩,⟨⟨Z298,(R (R Z4767 u63 63) u127 127),Z298,Z298⟩,⟨Z1304,Z6012,Z1304,Z1304⟩,⟨Z2219,(R (R (R Z7408 u16 16) u58 58) u80 80),Z2219,Z2219⟩,Z3319⟩,⟨⟨Z513,Z5015,Z513,Z513⟩,⟨(R u96 Z1445 96),Z6384,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2381 u106 106) u126 126),Z7513,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3575⟩,⟨⟨Z671,Z5242,Z671,Z671⟩,⟨Z1754,(R (R Z6764 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z7769 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R Z5336 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,(R Z6803 u58 58),Z1819,Z1819⟩,⟨(R u60 Z2648 60),(R (R Z7815 u58 58) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z185,Z4386,Z185,Z185⟩,⟨(R u88 Z1132 88),Z5621,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1974 u104 104),(R (R Z7035 u58 58) u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u88 Z2881 88)⟩,⟨⟨Z347,Z4821,Z347,Z347⟩,⟨Z1351,Z6128,Z1351,Z1351⟩,⟨(R u60 Z2248 60),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3384⟩,⟨⟨Z551,(R Z5084 u84 84),Z551,Z551⟩,⟨(R u93 Z1498 93),(R Z6524 u58 58),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7556 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5386 u84 84),Z926,Z926⟩,⟨Z1835,Z6843,Z1835,Z1835⟩,Z2731⟩,⟨⟨Z247,Z4608,Z247,Z247⟩,⟨(R u88 Z1179 88),Z5774,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2046,(R (R Z7197 u16 16) u80 80),Z2046,Z2046⟩,Z2999⟩,⟨⟨(R u1 Z408 1),Z4894,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z6310 u16 16) u80 80),Z1388,Z1388⟩,⟨Z2286,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2286,Z2286⟩,Z3455⟩,⟨⟨Z580,Z5132,Z580,Z580⟩,⟨(R u29 Z1565 29),(R Z6592 u58 58),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z7705 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4175,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z5449,Z988,Z988⟩,⟨(R Z1865 u104 104),(R (R Z6882 u58 58) u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2781 u126 126)⟩,⟨⟨Z286,Z4737,Z286,Z286⟩,⟨(R u88 Z1243 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7309,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z491,Z4961,Z491,Z491⟩,⟨Z1415,(R (R Z6341 u16 16) u80 80),Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3508⟩,⟨⟨(R Z612 u80 80),(R Z5204 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6680 u58 58),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z5523,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6946,Z1937,Z1937⟩,Z2841⟩,⟨⟨Z314,Z4779,Z314,Z314⟩,⟨Z1321,Z6032,Z1321,Z1321⟩,⟨Z2224,(R (R Z7414 u16 16) u80 80),Z2224,Z2224⟩,Z3325⟩,⟨⟨Z522,(R (R Z5028 u63 63) u127 127),Z522,Z522⟩,⟨(R u29 Z1471 29),(R Z6400 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),(R Z7519 u58 58),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3594⟩,⟨⟨Z714,Z5271,Z714,Z714⟩,⟨Z1761,(R (R Z6780 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7776,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4035,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5346 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z6812,Z1823,Z1823⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7824 u58 58),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4467 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1136 88),(R (R Z5646 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2022 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2916 u58 58) u61 61)⟩,⟨⟨Z360,(R (R Z4837 u63 63) u127 127),Z360,Z360⟩,⟨Z1356,(R Z6168 u64 64),Z1356,Z1356⟩,⟨(R u42 Z2253 42),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3395⟩,⟨⟨Z559,Z5096,Z559,Z559⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6544,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7582,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5411 u63 63) u84 84) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1839,Z6850,Z1839,Z1839⟩,Z2747⟩,⟨⟨Z263,(R (R Z4620 u63 63) u127 127),Z263,Z263⟩,⟨Z1186,(R (R Z5785 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2050,Z7208,Z2050,Z2050⟩,Z3041⟩,⟨⟨(R u65 Z441 65),Z4907,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1395,Z1395⟩,⟨(R Z2293 u124 124),(R (R Z7468 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3462⟩,⟨⟨(R Z590 u16 16),(R (R Z5156 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6620 u58 58) u104 104),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2517 113),(R (R Z7711 u64 64) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4190 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,Z5475,Z997,Z997⟩,⟨(R Z1870 u104 104),(R (R Z6932 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨Z290,(R (R Z4750 u63 63) u127 127),Z290,Z290⟩,⟨(R u29 Z1255 29),Z5980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R (R Z7400 u16 16) u80 80),Z2197,Z2197⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z502,Z4975,Z502,Z502⟩,⟨(R u60 Z1422 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),Z7490,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3530⟩,⟨⟨(R Z617 u80 80),Z5216,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6708 u58 58) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7743 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3800⟩⟩,⟨⟨⟨Z158,Z4314,Z158,Z158⟩,⟨(R u93 Z1088 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u46 46),Z6953,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z325 u39 39),(R Z4785 u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1333 u58 58),Z6052,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2235,(R (R Z7418 u16 16) u80 80),Z2235,Z2235⟩,Z3335⟩,⟨⟨Z536,(R (R Z5050 u63 63) u127 127),Z536,Z536⟩,⟨(R u93 Z1484 93),Z6428,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7524,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3632⟩,⟨⟨(R Z720 u80 80),(R (R Z5284 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1786 u39 39),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7786 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25740 ok25740)
