import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 1153011673687425032) (lf 57349)) (node (lf 1368103) (lf 94567664025616) (lf 9076689898154307928120) (lf 1368103)) (node (lf 581699) (lf 1080980466318344232) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 140747891343368) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 3162487) (lf 1153049057351761932) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 774704900767809564) (lf 3154436111) (lf 3154436111)) (node (lf 5436399631) (lf 1080958477025542188) (lf 5436399631) (lf 5436399631)) (node (lf 9224444023324234301610) (lf 1130512368053829652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 864777994370547742) (lf 101165136543766) (lf 44531361898505)) (node (lf 103916265447589) (lf 9298122869240100470812) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 8855392017465150701620) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1130534359360454692) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 14227767363) (lf 127556637229126) (lf 3825393685)) (node (lf 1548467) (lf 8855392005370522796062) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 14362001480) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 138004547862608) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1153022668803866632) (lf 872488965)) (node (lf 31338833174565) (lf 98965710602256) (lf 1153030369411907652) (lf 31338833174565)) (node (lf 5839069255) (lf 7084333445201925619756) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 85221547048972) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887580933094851559428) (lf 3408255) (lf 135249460641806) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 9297933718055750565916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 105564793733166) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177957) (lf 882790749182656534) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 10939334696) (lf 8560117995003019984918) (lf 12013707411)) (node (lf 65424767508503) (lf 1080950779504033822) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 1135006070600597556) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1130533259983028262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302683) (lf 1135039055815114819) (lf 17181638744) (lf 1302683)) (node (lf 4362575925) (lf 1134993975972691998) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 8855446079352376918102) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1099005862830047336) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 1062924286098538504) (lf 13221601413)) (node (lf 7046897705) (lf 963849490866438160) (lf 1107994367903793222) (lf 7046897705)) (node (lf 48933166964745) (lf 9297969755648862617644) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 10403037198) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 864770297789153296) (lf 972855590743834638) (lf 95118293049477)) (node (lf 7583670289) (lf 8264952078723155656732) (lf 7583670289) (lf 7583670289)) (node (lf 48933972254741) (lf 9298122879135705120814) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 13154607172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 127554355527716) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 8855220868584682405918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1008906380545622070) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 1098979474550980664) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10551960982613777399830) (lf 702640711539064848) (lf 1153012775078117412) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 963865983540641832) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 698134917183275016) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 6789041405042750504968) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 1153055654153191432) (lf 9597689991)) (node (lf 7315234853) (lf 138548129792016) (lf 140753058463824) (lf 7315234853)) (node (lf 1663115) (lf 11543314476) (lf 1663115) (lf 1663115)) (node (lf 108807456308923179341512744) (lf 1130533258372415502) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 878297595318222876) (lf 7305649324896429572116) (lf 87420906365063)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 819754096684089396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 16846340214) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838921751) (lf 954863182198366262) (lf 12348686392) (lf 5838921751)) (node (lf 4362543145) (lf 8855256897381701435422) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 117660629778496) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 108862053679174) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 819734300642836496) (lf 8560262118987189125158) (lf 1400995)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 882790748243132424) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 9127460872) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 747672310303211528) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 783705504831881232) (lf 1071957873766563896) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 14362001448) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 698140415009931276) (lf 7315693637) (lf 7315693637))) (node (node (lf 9195012228) (lf 3342711) (lf 7969669057857863204878) (lf 9195012228)) (node (lf 91277957943849737030778894) (lf 954848888546983964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698319) (lf 8264952088618760306734) (lf 7449698319) (lf 7449698319)) (node (lf 68726792429613) (lf 1130533258775068692) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5435957261) (lf 963857187447791646) (lf 118757322850326) (lf 5435957261)) (node (lf 134702591025317) (lf 131951865233436) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 8855401024664405458996) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 140748495478820) (lf 2007157) (lf 2007157))) (node (node (lf 5973155863) (lf 1135023667417153620) (lf 17181491270) (lf 5973155863)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 16912449608) (lf 2072797) (lf 2072797)) (node (lf 3350935) (lf 135250333057104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 9002893888271801679880) (lf 1409392645)) (node (lf 2751782921) (lf 7822239221555506102288) (lf 1098986069003206724) (lf 2751782921)) (node (lf 117661100425350) (lf 8264925065921484406828) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3539327) (lf 7305649321597894688782) (lf 86321394720907)) (node (lf 7583686701) (lf 783712101901647900) (lf 7583686701) (lf 7583686701)) (node (lf 1728595) (lf 963865983540854830) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 972862741730230294) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 8560181045397803286550) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 105565330604086) (lf 5973401673) (lf 5973401673)) (node (lf 9298262528114529304756) (lf 1130537658029604902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 17181769832) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 94562832187432) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1080981566769725526) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 1130534364192292972) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 140746615816200) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 1134986279256653840) (lf 9076770970644182138950) (lf 3154485291)) (node (lf 44535120437257) (lf 100067101294636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 747682759824424974) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 1080953530431176720) (lf 1153052356020912142) (lf 6346382602072256233604)) (node (lf 7583834129) (lf 810733703289798684) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632852) (lf 1008901982499110958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 1269840) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 1135002774548742190) (lf 17181212708) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 810734799177547806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 12214845494) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 1130512371275055172) (lf 1024123) (lf 1024123))) (node (node (lf 855771350710796430) (lf 9297861653864642740240) (lf 8707691955289546227748) (lf 855771350710796430)) (node (lf 1564735) (lf 819754091852234792) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 698139315229851656) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 9002677715489687502856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 90169349013516) (lf 10134610055)) (node (lf 130303739125925) (lf 6346391615862070296604) (lf 140753461166160) (lf 130303739125925)) (node (lf 15906611397) (lf 9298113870836938735660) (lf 15906611397) (lf 15906611397)) (node (lf 131957033582820) (lf 1130538755930636302) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96217938911367) (lf 954852741669879836) (lf 9002839851673342902292) (lf 96217938911367)) (node (lf 31339638464533) (lf 1080949679992668188) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 8265006135112823734324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 1130494776941264932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532435) (lf 954868679756505152) (lf 135252279214136) (lf 118208171532435)) (node (lf 12416630964) (lf 864777994706092062) (lf 12416630964) (lf 12416630964)) (node (lf 1663131) (lf 123158187999296) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902398014) (lf 1044943975603830854) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88253503491431971867082756) (lf 1008885487810969616) (lf 8707908129171172032550) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 954868679756480552) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 85221278613512) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 130851011411976) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 9002758780282980319240) (lf 1204359)) (node (lf 127005875364007) (lf 95667175669776) (lf 9076770962947600744504) (lf 127005875364007)) (node (lf 11953868501719538221060) (lf 1135030259721961512) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778560549) (lf 1130493675819008012) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3375485) (lf 91268994875406) (lf 9597722763)) (node (lf 105015105872015) (lf 10469310492) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879407054862) (lf 100067235512366) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13429788193594314358828) (lf 1130538756333289492) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724123619464) (lf 10603749406) (lf 135249997512726) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 10470015004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 123157382692916) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 891803996086911014) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5973155849) (lf 15033172035) (lf 15972810832) (lf 5973155849)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9298122900026426048596) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 1130533263338471512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 7969885227341442498568) (lf 4630683653)) (node (lf 57727112241161) (lf 9297978747454954586128) (lf 9076843027138708570180) (lf 57727112241161)) (node (lf 44535120453701) (lf 783720901618548780) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130534357749841932) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 878288798419763216) (lf 8560036925811680657422) (lf 10537246859)) (node (lf 4362461201) (lf 95667980976156) (lf 4362461201) (lf 4362461201)) (node (lf 16309199059) (lf 95665967923246) (lf 16309199059) (lf 16309199059)) (node (lf 16980484269) (lf 1098963531296833558) (lf 16980484269) (lf 16980484269))) (node (node (lf 1946329093) (lf 954857689941966892) (lf 8707908120375079010326) (lf 1946329093)) (node (lf 135802102669491) (lf 774706002158518302) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 12214403126) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260727) (lf 891813891691561016) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 103914386137229) (lf 138549404876924) (lf 135256305746036) (lf 103914386137229)) (node (lf 8389107757) (lf 1080958476085461032) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 131956428636256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490073) (lf 1130538762373087342) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1153040260990173192) (lf 2617319431)) (node (lf 11745452171) (lf 9298113855443775946768) (lf 1153049061244076102) (lf 11745452171)) (node (lf 57730333810761) (lf 8265006130714777223212) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 1130511268139532302) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 90169885884436) (lf 3154255887)) (node (lf 11216124835160998084624) (lf 100066027552796) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 119311307530389) (lf 11677974574) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 14496522328) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 11140726822) (lf 954862087049461892)) (node (lf 31339772813353) (lf 8855247890182446678046) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 105561572573248) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1130522266879852612) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140077751713934) (lf 6420178585559972954128) (lf 1153040262869221412) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1008905279020367912) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 10402988040) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 7969669054559328321544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 129751768203276) (lf 13355901063)) (node (lf 846771849111306380) (lf 711654507863588892) (lf 1153049062452035672) (lf 846771849111306380)) (node (lf 129757137682628) (lf 9298122878036193493036) (lf 129757137682628) (lf 129757137682628)) (node (lf 16108036326) (lf 16845537300) (lf 16108036326) (lf 16108036326))) (node (node (lf 783713206245908618) (lf 10940022812) (lf 140747421122580) (lf 783713206245908618)) (node (lf 93089501971846011145191444) (lf 8265096193911231774748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 864790092957876276) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 1130511269615927332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782210711) (lf 1135012667535679552) (lf 118760409858116) (lf 118209782210711)) (node (lf 499739) (lf 105563719991326) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 9298239982621621616704) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 1130534361642156102) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 6420241635954756255760) (lf 882806687403638840) (lf 99517413499013)) (node (lf 141300197728441) (lf 1135012667535654952) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 6125057697579801018376) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 828737103596027912) (lf 1597579)) (node (lf 1035923583015338118) (lf 7084360451406527102992) (lf 1153056756886061112) (lf 1035923583015338118)) (node (lf 15369674949) (lf 131949851967528) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 1130504670935449612) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3506557) (lf 9530114062) (lf 13624270987)) (node (lf 1071961176664260774) (lf 6715389547731715719196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 7822284274044454305838) (lf 7584096337) (lf 7584096337)) (node (lf 16980484331) (lf 1130493676490096662) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731948680) (lf 89620801896478) (lf 7969732112650693017622) (lf 9731948680)) (node (lf 9002857885867424645268) (lf 819741997224230942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 9298239976024551850036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 972868789379727398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261056277933621256) (lf 16107462768) (lf 129756868477016) (lf 1261056277933621256)) (node (lf 2056363) (lf 9298239963929923944478) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 1080980467258097748) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 1130538760896692312) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 9076689871766028861448) (lf 11074084997)) (node (lf 31338833158153) (lf 105562780467216) (lf 1044943972181082182) (lf 31338833158153)) (node (lf 48933703852103) (lf 7896017206044386557996) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 1130538755796418572) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 8781478919489890746382) (lf 9731940485)) (node (lf 3020234769) (lf 7084360458003596869660) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 954858786970566702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 16845684774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465157) (lf 11543273516) (lf 101166076067876) (lf 29139004465157)) (node (lf 101717107859607) (lf 774706005782396958) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376788) (lf 8855401025763917086774) (lf 14564376788) (lf 14564376788)) (node (lf 135805995245751) (lf 1130531062167699512) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873420) (lf 6420169578360718196752) (lf 7969741127546529169444) (lf 990895282651873420)) (node (lf 12953559197) (lf 819750793317302312) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 16107159664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 1152998479547695112) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 8781713103371979554824) (lf 4764852231)) (node (lf 3020251173) (lf 123154966773776) (lf 140751984590928) (lf 3020251173)) (node (lf 99135164195684672269221896) (lf 864785694911365164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 57731139051561) (lf 137998239399950) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3154370575) (lf 107212048416784) (lf 130851816718356) (lf 3154370575)) (node (lf 12282405043) (lf 7822284264148849655836) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 8264961099116549947444) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 15838961772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 1135006073083625524) (lf 135251071254566) (lf 2080563219)) (node (lf 3825655849) (lf 7084369466302363254814) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 9298113881832055013440) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 1071964473856475204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 86871082516496) (lf 7305793449980110340134) (lf 352291)) (node (lf 4228243487) (lf 98964502642728) (lf 4228243487) (lf 4228243487)) (node (lf 876611) (lf 747682759421771784) (lf 876611) (lf 876611)) (node (lf 3162407) (lf 91268592222216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3482023) (lf 8707754992490189996044) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 8855148809891132719132) (lf 8781713156148537688168) (lf 8707709974640019669132)) (node (lf 1062970471896088716) (lf 9298167914032467279916) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040960235) (lf 828747553519894548) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 1135014318951071772) (lf 9003074038853966594068) (lf 9346855575561)) (node (lf 134702591025331) (lf 954848891365916700) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 12080185396) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 1044925283906158628) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851410) (lf 1597512) (lf 135253084520516) (lf 963870386419851410)) (node (lf 1007679) (lf 1080950779504295966) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 1135012667670364224) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 118757658394704) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1026919682631049378) (lf 774698305577123856) (lf 891813886658396216) (lf 1026919682631049378)) (node (lf 140750441922748) (lf 138546787188776) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1098963530357309448) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 7969732104954111623176) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 6789149491433807593480) (lf 90119)) (node (lf 30239724216359) (lf 9297933711458680799248) (lf 1153030368606601272) (lf 30239724216359)) (node (lf 614467) (lf 14227767336) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 698136016963354636) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174032212100) (lf 3211639) (lf 5534689832924518449166) (lf 79174032212100)) (node (lf 7449468967) (lf 810733698323644444) (lf 7449468967) (lf 7449468967)) (node (lf 7449747471) (lf 138550008840236) (lf 7449747471) (lf 7449747471)) (node (lf 1941613) (lf 85222083919892) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 86866250981406) (lf 107762206408726) (lf 5435957263)) (node (lf 103916265447573) (lf 963856090620674076) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 116560312827956) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 1130537657895387172) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 14228676692) (lf 129755660517446) (lf 5972877333)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 1810645) (lf 15033172040) (lf 1810645) (lf 1810645)) (node (lf 3195139) (lf 130852286480464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 882780299124572168) (lf 1409359877)) (node (lf 22542605918217) (lf 9297969740255699828752) (lf 1044942872669454404) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 783720897994670124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 137998105182220) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 3441023) (lf 17181032462) (lf 9887652990688889487364)) (node (lf 3154485289) (lf 774704906270769180) (lf 3154485289) (lf 3154485289)) (node (lf 62127843385361) (lf 9298023799943902789678) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 891797948437413910) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 1335336) (lf 9076626829067826954262) (lf 14161191059)) (node (lf 65424633258007) (lf 10603528222) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 7822284278442500816950) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 1071947981182058534) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 1135039060579942512) (lf 129757942218856) (lf 1269907)) (node (lf 4362575917) (lf 783720896249823272) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 123159664394326) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 1108013062084804712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 1071931485487497224) (lf 11074183301)) (node (lf 7046766601) (lf 1008885487811231760) (lf 140750776565830) (lf 7046766601)) (node (lf 57729259986953) (lf 810742499382820908) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 16845488142) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 878307490117713936) (lf 8781623034677966864398) (lf 10537246853)) (node (lf 4362412049) (lf 8855247889082935050268) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 963865986225324078) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 16845930564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 1080959579020197934) (lf 129753378816036) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 131953610063926) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 1130537659237564472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399822) (lf 7822122127965194256400) (lf 7231952429390097743908) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 1008901980485435432) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1130480481410842632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 7969633025762309292040) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 1153056753664835592) (lf 10134560903)) (node (lf 7315234829) (lf 9664708624) (lf 1071986461069115472) (lf 7315234829)) (node (lf 15906463941) (lf 94566456295468) (lf 15906463941) (lf 15906463941)) (node (lf 13282128667113555558440) (lf 1071941932995690510) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387271) (lf 810737553593761820) (lf 8707601874500905631764) (lf 96216999387271)) (node (lf 16308920467) (lf 9298023790048298139676) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 864790089333997620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194641) (lf 2097307) (lf 7584194641) (lf 7584194641))) (node (node (lf 30238650327059) (lf 12215148598) (lf 118759604551736) (lf 30238650327059)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 9298122889031309770816) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 138001997496390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 864770297587630096) (lf 8781623047872106397734) (lf 1466531)) (node (lf 12953575583) (lf 1080963973643681832) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1130511267736879112) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 118756383326216) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7969741112153366380552) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7895990169053459496976) (lf 1107986671322398776) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 117656200593448) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 10403020812) (lf 7315693605) (lf 7315693605))) (node (node (lf 9664798854) (lf 3449251) (lf 8781325797102559870990) (lf 9664798854)) (node (lf 96218744414351) (lf 963856087935942684) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449665551) (lf 98967723868206) (lf 7449665551) (lf 7449665551)) (node (lf 13429788193594314408036) (lf 1071941933398343700) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435957257) (lf 1080950779504255006) (lf 127553416003606) (lf 5435957257)) (node (lf 134702591025301) (lf 9298239962830412316700) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 117659824472116) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415253) (lf 1130504672680280102) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3825377289) (lf 116559172321364) (lf 14496235600) (lf 3825377289)) (node (lf 1564843) (lf 117658348077086) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 1032264) (lf 1810589) (lf 1810589)) (node (lf 3416479) (lf 138005219033168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9076680864566774104072) (lf 2483134469)) (node (lf 7046766631) (lf 8264961079325340647440) (lf 1107993268392165444) (lf 7046766631)) (node (lf 126457193447558) (lf 8855220876281263800364) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 1335363) (lf 8560027918612425900046) (lf 95117487743115)) (node (lf 4362461225) (lf 7822203199355556839452) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 1080959575597318190) (lf 5839167571) (lf 5839167571)) (node (lf 16980484325) (lf 1044920335768289302) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 864785697394393132) (lf 972859988790345750) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332425) (lf 9298023804341949300790) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 1107976778201088038) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020038606868) (lf 1335422) (lf 135255768875116) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 954857684640038952) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 138552827412566) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375385) (lf 1130537662727225452) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3440993) (lf 8560262102494514708488) (lf 1105927)) (node (lf 11745468587) (lf 79173293506576) (lf 1153040265150922822) (lf 11745468587)) (node (lf 57730333745221) (lf 819749698637578284) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1130494775464869902) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 1080971122617221136) (lf 82473304375316) (lf 1171471)) (node (lf 11216124835161132335144) (lf 7084369465202851627036) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974708232082422267924) (lf 131953073193006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268718) (lf 2056272) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 810733704834072708) (lf 1135014320159031342) (lf 101166210285606) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 7822230222052832739358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1135007170112225334) (lf 680011) (lf 680011)) (node (lf 1040507) (lf 107762542051396) (lf 1040507) (lf 1040507))) (node (node (lf 999886538786652302) (lf 702640715162943504) (lf 1153029267752779812) (lf 999886538786652302)) (node (lf 4362592311) (lf 98960878764072) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 1130484879457419272) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 82472499068936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 101164465455116) (lf 11208351879)) (node (lf 130303739125901) (lf 6641539521041959993372) (lf 140753863868496) (lf 130303739125901)) (node (lf 14832672909) (lf 954857687458938924) (lf 14832672909) (lf 14832672909)) (node (lf 131957033582820) (lf 698140415546802196) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6420178585566483398790) (lf 963856087936163868) (lf 1153029266679037972) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 10469572636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 8855301945472603127860) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 828752501791981604) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145171) (lf 1080969474624847936) (lf 17181376568) (lf 118209782145171)) (node (lf 12886417590) (lf 7822284265248361283614) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956932425629850) (lf 9298167925027583557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 1130531063107223622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 1080943082922639376) (lf 1153049059096592422) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1008911876090232872) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 137997836746760) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 134149546344456) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1153012773199069192) (lf 1335431)) (node (lf 127005338427527) (lf 9297942718657935556624) (lf 1153040264211398712) (lf 127005338427527)) (node (lf 11953940559313576148996) (lf 123153758814248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 747682759690207244) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3391869) (lf 101164599672846) (lf 11476770955)) (node (lf 131403384938639) (lf 1134992876326158364) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 9297978763947629002798) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091627) (lf 10403102742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724123619464) (lf 1134996726899245086) (lf 17181098006) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 1134992876461064220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 1130512369261789222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261056275651919880) (lf 15033983072) (lf 16509747280) (lf 1261056275651919880)) (node (lf 1466523) (lf 9298167906335885885470) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 963886876946251860) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 1071975468972752984) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 8560181037701221892104) (lf 4630814725)) (node (lf 3825541157) (lf 819734305474789392) (lf 1153049061109858372) (lf 3825541157)) (node (lf 48933166964805) (lf 6715425585324827770924) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1098963530625744908) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988683) (lf 774708755769425936) (lf 1153012773601722382) (lf 11610988683)) (node (lf 7583834159) (lf 9297942725255005323292) (lf 7583834159) (lf 7583834159)) (node (lf 14295916691) (lf 8855392014166615818286) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 11007123492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3557007381) (lf 1080958479508570156) (lf 1153049058022850582) (lf 3557007381)) (node (lf 105015777091751) (lf 7895981169550786134046) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 116560447045686) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975162455) (lf 1130512370469748792) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 846763051944411276) (lf 138546921832515) (lf 17181868148) (lf 846763051944411276)) (node (lf 8389107741) (lf 11543085096) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 138553498501216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 1130538762775740532) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 8707908112678497615880) (lf 4764803079)) (node (lf 15772016811) (lf 954842294296150032) (lf 1153051260267364422) (lf 15772016811)) (node (lf 48933703852041) (lf 8855301941074556616748) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 891797947900542990) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 1134986279256612880) (lf 101165002326036) (lf 25840603750411)) (node (lf 1466419) (lf 9297978754052024352796) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1135002772065714222) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 16846094424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 12080021539) (lf 118758396592166) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 98966650126366) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 7896161332227578953792) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1044942876092203076) (lf 2056427) (lf 2056427))) (node (node (lf 1335331) (lf 7084261372214724771856) (lf 8707908128071660404772) (lf 1335331)) (node (lf 4228309039) (lf 1080962874132037672) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 16845438984) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 8559964864919107715080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 135249326424076) (lf 13356032135)) (node (lf 1062952877763674276) (lf 7822131141761518780444) (lf 9076870059731589120088) (lf 1062952877763674276)) (node (lf 120959836651660) (lf 963864886713696300) (lf 120959836651660) (lf 120959836651660)) (node (lf 16108036324) (lf 1130493676355878932) (lf 16108036324) (lf 16108036324))) (node (node (lf 783713206245908614) (lf 10469531676) (lf 9002983966861419020308) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 8855392004271011168284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 963869282075738164) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753663541484) (lf 891802896575283236) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118209782145159) (lf 116553870278723) (lf 127556503011396) (lf 118209782145159)) (node (lf 1007677) (lf 9298023791147809767454) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 1080969472141819968) (lf 6510321693) (lf 6510321693)) (node (lf 141303419248833) (lf 1130537660177088582) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 125906229502117) (lf 6641602564839673528336) (lf 7969876246530466807864) (lf 125906229502117)) (node (lf 106115624304824) (lf 117653516124200) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 6789140484234552836104) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 7969822176946659196936) (lf 1335443)) (node (lf 1035927981061849222) (lf 810727102596153360) (lf 891820483728162884) (lf 1035927981061849222)) (node (lf 14295801989) (lf 16912449576) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 882790748511567884) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 118756785979406) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 7084324429206577840156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223377) (lf 7896071250339426730030) (lf 6510223377) (lf 6510223377)) (node (lf 139104127639725) (lf 747682760361295894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731932296) (lf 94568939094056) (lf 7305739397988488773654) (lf 9731932296)) (node (lf 1499191) (lf 864777994169024542) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1080962875072053300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 1130522264866586662) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 16107044931) (lf 130856380121176) (lf 237595)) (node (lf 2056347) (lf 1080950780444147742) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 138552693194836) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1130533264412213352) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 1153030365385375752) (lf 13221568645)) (node (lf 57728185999397) (lf 9298023783451228373008) (lf 1062958370958999622) (lf 57728185999397)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 698139315632504846) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293082253) (lf 810727102260609040) (lf 1153029266276384782) (lf 95118293082253)) (node (lf 7583670313) (lf 810733699665920028) (lf 7583670313) (lf 7583670313)) (node (lf 1744981) (lf 8265105211006091182126) (lf 1744981) (lf 1744981)) (node (lf 7584210991) (lf 12349300792) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 1135014320024813612) (lf 108862657576996) (lf 46732801187861)) (node (lf 135802102669479) (lf 7084333437505344225310) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163414) (lf 117659958689846) (lf 15034163414) (lf 15034163414)) (node (lf 135805189939383) (lf 1130533261190987832) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8117414155484147122316) (lf 6641530507245635469328) (lf 8560036937906308562980) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 864786790262095912) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 1135039055949430896) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473693) (lf 78074452492296) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 9003074032256896827400) (lf 2617434119)) (node (lf 7315234859) (lf 9298167898639304491024) (lf 1062977062656868432) (lf 7315234859)) (node (lf 99135754527527676485861384) (lf 954857684640268332) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 972862741193359374) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81604190059559036492267526) (lf 878288799225069596) (lf 134150351650836) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 7896071240443822080028) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 8855256909476329340980) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 15973179502) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 1135006070465912884) (lf 17181229094) (lf 3691241495)) (node (lf 35737953542185) (lf 819741998432305182) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 954868682575216704) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 1130534361507938372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 711647914417700880) (lf 1153029267886997542) (lf 417827)) (node (lf 8523341871) (lf 864791188308672552) (lf 8523341871) (lf 8523341871)) (node (lf 942147) (lf 1130494775062216712) (lf 942147) (lf 942147)) (node (lf 3211559) (lf 101164197019656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899086345) (lf 3178869) (lf 140746884251660) (lf 4899086345)) (node (lf 1062952877763625100) (lf 86871887822876) (lf 1153051262549065832) (lf 1062952877763625100)) (node (lf 129757137633420) (lf 1008900882987483180) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906726091) (lf 1130504671472320532) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 107212853723164) (lf 1153051256911921172) (lf 1140973581)) (node (lf 99517816152213) (lf 8265105201110486532124) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1135006070465953844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 1130531060825522212) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 138546787188803) (lf 17181474884) (lf 963870385950048390)) (node (lf 417835) (lf 10603790366) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 14227767368) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 138003205521488) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1026915284114751620) (lf 7822194185559232315408) (lf 7969885253729721565240) (lf 1026915284114751620)) (node (lf 140750441922744) (lf 8456306728) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1130537656016338952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 8560027915313891016712) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 774698309201002512) (lf 972878680488017976) (lf 88858040197222780681601030)) (node (lf 680003) (lf 116556688949288) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 698139315498287116) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174032212100) (lf 3252619) (lf 9002677718788222386190) (lf 79174032212100)) (node (lf 7449468943) (lf 864776894657396764) (lf 7449468943) (lf 7449468943)) (node (lf 7449698375) (lf 11543756844) (lf 7449698375) (lf 7449698375)) (node (lf 68726792478765) (lf 972862741596012564) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140957193) (lf 954852741804097566) (lf 108861718052886) (lf 1140957193)) (node (lf 134702859493557) (lf 123155772080156) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 9298113875234985246772) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 1107975678689460260) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393673) (lf 1135023665269669972) (lf 130855172161606) (lf 3825393673)) (node (lf 1548443) (lf 9298113863140357341214) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 16107044936) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 138004682096720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 8707745983091911983112) (lf 2483101701)) (node (lf 57727112241189) (lf 810727106220032016) (lf 1062957271447371844) (lf 57727112241189)) (node (lf 127008023044231) (lf 7822203208151649861676) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 972862741059141644) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 6125057700878335901710) (lf 9887652997285959254020)) (node (lf 4362461229) (lf 6715398554930970476572) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192721) (lf 864786794422992942) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 1130512368188047382) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 548904) (lf 7305793441184017317910) (lf 12013723795)) (node (lf 65424633159703) (lf 1134993975837786142) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 8265006136212335362102) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 1130534359494672422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 16912769148) (lf 130857453863016) (lf 1269899)) (node (lf 4362575901) (lf 810742494416699432) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 131955757547606) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 1130538761970434152) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1098953083654373384) (lf 13221666949)) (node (lf 57728185999369) (lf 1080943082922901520) (lf 8560262136579375169606) (lf 57728185999369)) (node (lf 48933703852101) (lf 7084369473998944649260) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 738675560569667598) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 79169669586960) (lf 1153040261392826382) (lf 11610988677)) (node (lf 7583834153) (lf 98966515908636) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726248130400632900) (lf 8855446057362144362542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436268774) (lf 13288824902) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108525670533) (lf 11678277678) (lf 130852890460196) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 783713205037154334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1080963974583681078) (lf 1007709) (lf 1007709)) (node (lf 135805122822326) (lf 1130538758749208632) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 86441664369572064459407374) (lf 8855139796094808195088) (lf 7969822192339821985828) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 1080959575597105192) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 698136016694919176) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 8559928836122088685576) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 78074720927756) (lf 11208302727)) (node (lf 59926403915789) (lf 1134986279391297552) (lf 140753326932048) (lf 59926403915789)) (node (lf 13624713357) (lf 7896161321232462676012) (lf 13624713357) (lf 13624713357)) (node (lf 13282160193960348811304) (lf 1130534357884059662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 96217938927759) (lf 864776894858919964) (lf 9002749779680795328532) (lf 96217938927759)) (node (lf 8929043885775664726162) (lf 864776898818342940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 7822284277342989189172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584161873) (lf 2097403) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832447049751) (lf 12214362166) (lf 127555697705016) (lf 47832447049751)) (node (lf 105565532897460) (lf 9297978755151535980574) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 963875881829974080) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 972886381565771846) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 79169669365776) (lf 9002983976757023670310) (lf 1351717)) (node (lf 12819292335) (lf 12214255656) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 891797947497889800) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 127552476479496) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 8560036922513145774088) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8264925050528321617936) (lf 140749837041720) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1080987063388209192) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 16845471756) (lf 7852564549) (lf 7852564549))) (node (node (lf 9664798852) (lf 3187075) (lf 1153003977508569102) (lf 9664798852)) (node (lf 131403384971431) (lf 1008892084880736284) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054918) (lf 7896026214343152943150) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429734148749317144620) (lf 1130534358286712852) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389073414974177288) (lf 10603487262) (lf 129752439291926) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 1080949680932519964) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 9298122882434240004148) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 882796796832153638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972860937) (lf 14362632278) (lf 15570108496) (lf 5972860937)) (node (lf 1564827) (lf 9298122870339612098590) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 138546921832520) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1044953871208480856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153029265873731592) (lf 4630618117)) (node (lf 31338833174537) (lf 8855256889685120040976) (lf 140750642348100) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130533258238197772) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731940491) (lf 878287698908119056) (lf 8781388847497343172622) (lf 9731940491)) (node (lf 3154452497) (lf 8264925057125391384604) (lf 3154452497) (lf 3154452497)) (node (lf 102158438002440724053245970) (lf 11677532206) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590573) (lf 1071941933532561430) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946329107) (lf 878307491996762156) (lf 1044917583902015510) (lf 1946329107)) (node (lf 101717107957927) (lf 6715389548831227346974) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 864791192469504054) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 1130538757541249062) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 1032259) (lf 135255903092846) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 963864884028997672) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 14362329174) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1099009161364930670) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 8707836055084459556872) (lf 1006706695)) (node (lf 11611234443) (lf 8855391997673941401616) (lf 8707908146763358076998) (lf 11611234443)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 1130504671069667342) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 10939924496) (lf 7305586274501646270484) (lf 25840603766799)) (node (lf 11216124825265393434640) (lf 7822239228152575868956) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 102762974726248130400518164) (lf 1080959576537169966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436235950) (lf 14496235547) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 954848892909928580) (lf 98960878886964) (lf 107763280150566) (lf 954848892909928580)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 963875879145504832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007723) (lf 138001863278660) (lf 1007723) (lf 1007723))) (node (node (lf 999903581552459926) (lf 711647908646338576) (lf 8707755005684329529380) (lf 999903581552459926)) (node (lf 4362592303) (lf 954862082686615592) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 698140414741495816) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 6051207670890045292552) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 9395896332) (lf 13355835527)) (node (lf 130304812884133) (lf 6715326497336932417564) (lf 140753998102608) (lf 130304812884133)) (node (lf 15906414733) (lf 8855401020266358947884) (lf 15906414733) (lf 15906414733)) (node (lf 131957033582820) (lf 9932333076) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 711647915559436422) (lf 1008895937198424092) (lf 9002902902068126203924) (lf 711647915559436422)) (node (lf 64325255864341) (lf 1134992876326420508) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 105565196386356) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 1130504672546062372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985488007) (lf 12886237248) (lf 108864805060676) (lf 100615985488007)) (node (lf 12886417588) (lf 8265006123018195828766) (lf 12886417588) (lf 12886417588)) (node (lf 1810525) (lf 1008911878103760960) (lf 1810525) (lf 1810525)) (node (lf 141304224686305) (lf 1130533262130511942) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88255274414891845003001860) (lf 9664004112) (lf 1153052357631524902) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1080969471201902632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130522262853320712) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 135249057988616) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 7231952413996934955016) (lf 1597575)) (node (lf 819750800901554310) (lf 783705508455759888) (lf 8707908139066776682552) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 16107044904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1130494775330652172) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3416479) (lf 107761669537806) (lf 13624254603)) (node (lf 131404458745999) (lf 85770363011100) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 819750798149206062) (lf 7583965257) (lf 7583965257)) (node (lf 16175177963) (lf 16845553686) (lf 16175177963) (lf 16175177963))) (node (node (lf 79724123619464) (lf 1134993975838007326) (lf 6789140491931134230550) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 774706000279437342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1008905281033994292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 91269867634726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056277933637652) (lf 1135030262339436640) (lf 2097232) (lf 1261056277933637652)) (node (lf 2056371) (lf 1008893186406088734) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 123159530176596) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1130534362850115672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 8707754990291166740488) (lf 9463472261)) (node (lf 2751766537) (lf 7822284257551779889168) (lf 1153052359644790852) (lf 2751766537)) (node (lf 57729259987013) (lf 7084360466799689891884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130537656284774412) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 774698305241579536) (lf 7305739393590442262542) (lf 86321394720901)) (node (lf 7583686673) (lf 783712105525526556) (lf 7583686673) (lf 7583686673)) (node (lf 16309215443) (lf 116559910174766) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 16845668388) (lf 1957999) (lf 1957999))) (node (node (lf 5704491029) (lf 1080958476085649452) (lf 1153052356557783062) (lf 5704491029)) (node (lf 105015777091735) (lf 8855211861385427648542) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687700) (lf 9298113876334496874550) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 138001057972280) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990878240020267148) (lf 138551552360572) (lf 17181884534) (lf 990878240020267148)) (node (lf 12953559221) (lf 94566456066088) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 15033417824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 76974940848136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 9076842994153359736840) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 117657408552976) (lf 1153052359779008582) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 105564659515436) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1130512367651176462) (lf 1908841) (lf 1908841))) (node (node (lf 2080497675) (lf 1135014318145765392) (lf 9932767252) (lf 2080497675)) (node (lf 3691421747) (lf 819740902544556060) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 7084369478396991160372) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 15570526312) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087519248516) (lf 12080930868) (lf 127554489745446) (lf 954862087519248516)) (node (lf 35737953558569) (lf 9297969747952281223198) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 8855392024062220468288) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 1130531062973005892) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 711647910793822224) (lf 1153049058962374692) (lf 303139)) (node (lf 4228309023) (lf 12080021544) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 738675560167014408) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 8707538817509052563464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305649320498383061004) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1153052360986968152) (lf 1062944631225090188)) (node (lf 129755929673868) (lf 8855446056262632734764) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 8707908119275567382548) (lf 783713206178758790)) (node (lf 101716973740197) (lf 116558702215196) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 1008905279020531764) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753663541480) (lf 1130512369127571492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 819742003734659206) (lf 589859) (lf 129755526299716) (lf 819742003734659206)) (node (lf 516147) (lf 864777998329970718) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 138551351017536) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569248) (lf 1107994370387132486) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 125906229436549) (lf 6715389541134645952528) (lf 8560172056890246201400) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 131948912115752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1071941932593037320) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 7231862342004387381256) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 8560117987306438590472) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 1032232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 891797947766325260) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3359103) (lf 129751902421006) (lf 1155085)) (node (lf 1071961176664260750) (lf 7895981168451274506268) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965201) (lf 8265006131814288850990) (lf 7583965201) (lf 7583965201)) (node (lf 15906726061) (lf 1130494776001740822) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 107213926793256) (lf 828744800177422358) (lf 1543675923)) (node (lf 31339772698647) (lf 86866250760222) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 138550545711156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 1044926383417786406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 16107724912) (lf 134154915053656) (lf 253979)) (node (lf 9224227824150015983770) (lf 138549069316126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 14228111444) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 1071984265065775208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 972852292208951304) (lf 10000375941)) (node (lf 57727112224777) (lf 864770301748576272) (lf 1071965570347958342) (lf 57727112224777)) (node (lf 44535120453641) (lf 8855247897879028072492) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 698140415144149006) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279629) (lf 819734301515366416) (lf 7969885230639977381902) (lf 10537279629)) (node (lf 4362444817) (lf 7822230220953321111580) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158293) (lf 8855401021365870575662) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735147) (lf 16845832248) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339626131) (lf 864786796906020910) (lf 11006509092) (lf 99516339626131)) (node (lf 135802102669463) (lf 783713201413275678) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163412) (lf 963870384271835190) (lf 15034163412) (lf 15034163412)) (node (lf 135805928259798) (lf 1071957876786708536) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302559) (lf 6715317483540607893520) (lf 8707610890496253411364) (lf 1302559)) (node (lf 12685058221) (lf 95662343831592) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 16912466044) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 6051171642093026263048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 1153051256106614792) (lf 4764917767)) (node (lf 59926403964941) (lf 131951059927056) (lf 1071984262045827152) (lf 59926403964941)) (node (lf 1663051) (lf 963864884029227052) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1044920335231418382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 878296495806578716) (lf 135249863294996) (lf 87420906365067)) (node (lf 16308936883) (lf 8265006121918684200988) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 100067638165556) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211025) (lf 16846274670) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838725143) (lf 864791188308672547) (lf 107764488110136) (lf 5838725143)) (node (lf 4362543157) (lf 7896026205547059920926) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 1098986071620747332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 774698303698042896) (lf 1044926379995037734) (lf 1351843)) (node (lf 8523341855) (lf 100060390408232) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 107761266884616) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926016521) (lf 3195253) (lf 1153040261258608652) (lf 40134926016521)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1153052362060709992) (lf 1433647)) (node (lf 5436432455) (lf 131952938975276) (lf 5436432455) (lf 5436432455)) (node (lf 15906726059) (lf 882790749048438804) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 86865915215902) (lf 90170020102166) (lf 44531361898509)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 98964502806580) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896979) (lf 1130533259848810532) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870386419851398) (lf 138551552344136) (lf 13288210502) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 1134993975838048286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 1008923970718318664) (lf 1843421) (lf 1843421)) (node (lf 141303352131776) (lf 127553751547984) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1026919682161262724) (lf 8264916043329066860560) (lf 8560181064089500958776) (lf 1026919682161262724)) (node (lf 140750441906360) (lf 963886874261880872) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1107970729612066824) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 8707601867903835865096) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 7305658325498614562824) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 7084333429808762830864) (lf 1044936275599687736) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1080981565829988392) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130484879725854732) (lf 7852630117) (lf 7852630117))) (node (node (lf 79174032212100) (lf 3277175) (lf 82472901722126) (lf 79174032212100)) (node (lf 61026049777679) (lf 85766739132444) (lf 61026049777679) (lf 61026049777679)) (node (lf 5033746447) (lf 1135001672554086444) (lf 5033746447) (lf 5033746447)) (node (lf 68727060930605) (lf 1044920335634071572) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 954849988058832926) (lf 10066984982) (lf 44531361882121)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 954862085505450036) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056519836713138) (lf 1130538757407031332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 1135023662652096579) (lf 135253218738246) (lf 5972877321)) (node (lf 2056381) (lf 954849990877544478) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 131949851967560) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 138005084799056) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 8781532959386884407304) (lf 4630585349)) (node (lf 3825541159) (lf 7084369458605781860368) (lf 1071964470836330564) (lf 3825541159)) (node (lf 126458200121538) (lf 7895990184446622285868) (lf 126458200121538) (lf 126458200121538)) (node (lf 9003074085041038983332) (lf 1130522263121756172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887652997286160605188) (lf 3506559) (lf 7231862345302922264590) (lf 9887652997286160605188)) (node (lf 3154485265) (lf 7084333436405832597532) (lf 3154485265) (lf 3154485265)) (node (lf 12396716473473078722576) (lf 954858784151896110) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091565) (lf 85222218137622) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 8560172038198548529174) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 86869874638878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 8855301946572114755638) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 1098969578946330662) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286173) (lf 16912449603) (lf 135255500439656) (lf 1286173)) (node (lf 8389140541) (lf 864785690750451752) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 9298239994716249522262) (lf 15101321375) (lf 15101321375)) (node (lf 3457297) (lf 140753058881640) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1107960283043332104) (lf 13221798021)) (node (lf 1400875) (lf 9664266256) (lf 8781623065464292442182) (lf 1400875)) (node (lf 57729796874309) (lf 8264961094718503436332) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130493675953225742) (lf 16577847527) (lf 16577847527))) (node (node (lf 11611119757) (lf 954842291477438480) (lf 1153049057485979662) (lf 11611119757)) (node (lf 7583637521) (lf 9297969746852769595420) (lf 7583637521) (lf 7583637521)) (node (lf 102762089264516544363790356) (lf 123156980039726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 16845946950) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136348821) (lf 11677491246) (lf 135250937036836) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 138550679928886) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 891820488761327684) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 85771570872336) (lf 8560118002699601379364) (lf 122606218043535)) (node (lf 16980091037) (lf 11677319208) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 1130481580922486792) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473695) (lf 8707502788712033533960) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3457387) (lf 82472767504396) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 711654505716105244) (lf 1108016358136594512) (lf 90673421238057828838834188)) (node (lf 15906463885) (lf 116559775957036) (lf 15906463885) (lf 15906463885)) (node (lf 13282160193960214593576) (lf 1107970730014720014) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96217938911371) (lf 107212853280796) (lf 8707691946493453205524) (lf 96217938911371)) (node (lf 1482805) (lf 963856087936204828) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 7896071253637961613364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 747687708499165220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 105557948653632) (lf 129754720993336) (lf 100615985488019)) (node (lf 105565532897460) (lf 819742002056183838) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 8855446067257749012544) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 1130522267014070342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078370853) (lf 954842291477217296) (lf 1153040263003439142) (lf 29140078370853)) (node (lf 12819292319) (lf 1135007169977434152) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130512367248523272) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 129751499767816) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8707610875103090622472) (lf 1138823)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 8560262128882793775160) (lf 100617059360903)) (node (lf 1613893) (lf 15033172008) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 738675560435449868) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3219847) (lf 90169483231246) (lf 1006739467)) (node (lf 131403384971407) (lf 1080949679992406044) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322848423588385046542) (lf 8264961095818015064110) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429788193594314407980) (lf 1130537656821645332) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 79724190736521) (lf 10940039198) (lf 130851950936086) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 963869284760207412) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 1130511269750145062) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5973155861) (lf 14362001475) (lf 15838576720) (lf 5973155861)) (node (lf 2056383) (lf 963857190132301854) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 117661971955796) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1130531064315183192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 891787498379329544) (lf 2483200005)) (node (lf 57728185999399) (lf 100065222246416) (lf 1153040265016705092) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 9297942734051098345516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 1071941932861472780) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 711647910458277904) (lf 7969741115451901263886) (lf 95118293049483)) (node (lf 7583686697) (lf 8855220867485170778140) (lf 7583686697) (lf 7583686697)) (node (lf 14430150867) (lf 1135002771931070510) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 1130534358420930582) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465171) (lf 94562832375852) (lf 140747555340310) (lf 29139004465171)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 963870381587365942) (lf 5973385289) (lf 5973385289)) (node (lf 69826975260759) (lf 882806692436803640) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 85837127663780156267462668) (lf 1597566) (lf 17181818990) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1008900880973791272) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800657) (lf 1135024762298269782) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424537) (lf 1108016360619688046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 8781623031379431981064) (lf 1543577607)) (node (lf 15772000427) (lf 116557896908816) (lf 9076843028238220197958) (lf 15772000427)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 882790748645785614) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080514063) (lf 9664225296) (lf 675621313334919188) (lf 2080514063)) (node (lf 11216124835161132302352) (lf 7896026204447548293148) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 119311307530437) (lf 138550143057966) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407344877742) (lf 14496784472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087519248530) (lf 954862087988478004) (lf 108862791794726) (lf 954862087519248530)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 12885491776) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 972885282054144068) (lf 2072827) (lf 2072827))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 8560262117887677497380) (lf 999903581552459918)) (node (lf 4362592287) (lf 963869282075574312) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1130485978969063432) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 675614716265152520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 118756651761676) (lf 11208417415)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 8707908156658962727000) (lf 130303739076749)) (node (lf 15906611341) (lf 117659287601196) (lf 15906611341) (lf 15906611341)) (node (lf 15638249700) (lf 10403086356) (lf 15638249700) (lf 15638249700))) (node (node (lf 783705509597364358) (lf 1080971123422527516) (lf 1098959680724140052) (lf 783705509597364358)) (node (lf 64324987297813) (lf 85770363273244) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 9298023803242437673012) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 882795697320525860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532423) (lf 12885450816) (lf 13153992772) (lf 118208171532423)) (node (lf 516157) (lf 8855301933377975222302) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 131954281152576) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686273) (lf 1071965573368102982) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88255274414894044026257412) (lf 79173293244432) (lf 7305793459875714990136) (lf 88255274414894044026257412)) (node (lf 141300197744825) (lf 12885426216) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1044920334828765192) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 17180983304) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 7305739390291907379208) (lf 1204363)) (node (lf 1035927981531652258) (lf 6715425569931664982032) (lf 1153049060304551992) (lf 1035927981531652258)) (node (lf 11953940565910645915652) (lf 1135039055815114792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 828747552983023628) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3441021) (lf 108861181181966) (lf 11476787339)) (node (lf 855780147877691534) (lf 6641602571436743295004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 864786790799114286) (lf 5436416017) (lf 5436416017)) (node (lf 132507057873069) (lf 738675561106538518) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731948684) (lf 1135014319085289502) (lf 7305649325995941199894) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 783713199668396062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 131953475846196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 137999850012710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1261056277933637640) (lf 123156242088032) (lf 127557845188696) (lf 1261056277933637640)) (node (lf 1400987) (lf 131951999451166) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 131955623329876) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 1130537661385048152) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 9002902895471056437256) (lf 10000343173)) (node (lf 7046766629) (lf 8855301925681393827856) (lf 972886377069412422) (lf 7046766629)) (node (lf 40136939708425) (lf 7822230229749414133804) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1107970729880502284) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 878296495001272336) (lf 828740402130911246) (lf 95117487743109)) (node (lf 4362444841) (lf 6715425576528734748700) (lf 4362444841) (lf 4362444841)) (node (lf 14430134419) (lf 9298113871936450363438) (lf 14430134419) (lf 14430134419)) (node (lf 8523751535) (lf 11141341222) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704687637) (lf 11544059948) (lf 91270471270436) (lf 5704687637)) (node (lf 135802505339063) (lf 94568603549726) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687700) (lf 954863185017077814) (lf 123159866687700) (lf 123159866687700)) (node (lf 13798700558169410289718) (lf 1130522266074546232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873428) (lf 702640709391581200) (lf 6789149506826970382372) (lf 990895282651873428)) (node (lf 12953559213) (lf 810743593928343592) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 138554572243056) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 8707493781512778776584) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 1153049057083326472) (lf 2617368583)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1044953867785797712) (lf 1417261)) (node (lf 57730333745161) (lf 9298023798844391161900) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 85221681266702) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080497671) (lf 89619862372368) (lf 118757188632596) (lf 2080497671)) (node (lf 92487031301390908245950482) (lf 864776895194464284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 7896026217641687826484) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 16846225512) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 12080144436) (lf 130853024677926) (lf 1237015)) (node (lf 4362543159) (lf 810734802801426462) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 116561118134336) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 1130533261996294212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 8855148803294062952464) (lf 8560118003799113007142) (lf 319523)) (node (lf 8523341879) (lf 1135006070465789992) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 1130493675550572552) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 90169080578056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3408241) (lf 738667310071709708) (lf 1122313)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 1153055659521900632) (lf 1062952877763674252)) (node (lf 129757137682572) (lf 123156845821996) (lf 129757137682572) (lf 129757137682572)) (node (lf 109412288176133265261412394) (lf 1130494775867523092) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 1134996726765027356) (lf 1153049057888632852) (lf 1187857)) (node (lf 101716973740181) (lf 9298113862040845713436) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317907527) (lf 1080962874132201524) (lf 65427317907527) (lf 65427317907527)) (node (lf 140753663525096) (lf 1130522264732368932) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963857191810515078) (lf 589891) (lf 130855037943876) (lf 963857191810515078)) (node (lf 516123) (lf 963857187447832606) (lf 516123) (lf 516123)) (node (lf 6241820701) (lf 12885934144) (lf 6241820701) (lf 6241820701)) (node (lf 141304157569216) (lf 1130538759688732742) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 810742502000967812) (lf 7084324422609508073488) (lf 1153029269094957112) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 589864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130534357481406472) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 7305649318299359805448) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1089541) (lf 3359055) (lf 9076626821371245559816) (lf 1089541)) (node (lf 2751782949) (lf 8855247882485865283600) (lf 9076689904751377694788) (lf 2751782949)) (node (lf 1630279) (lf 138546921832488) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130512367516958732) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 3383707) (lf 130851414065166) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 94568469331996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 8855301942174068244526) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1130504671606538262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 95668450738216) (lf 7969822184643240591382) (lf 10134659219)) (node (lf 65424767508519) (lf 1008893184392364062) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 12080627764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 1130531060959739942) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286299) (lf 1135039058432458864) (lf 135254426697816) (lf 1286299)) (node (lf 1548349) (lf 10604232734) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 1135023662786642004) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 1130534363923857512) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 1044909887320621064) (lf 11074117765)) (node (lf 3825541129) (lf 954842291477479440) (lf 1098987168514834502) (lf 3825541129)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130485979371716622) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 8781541969884674048014) (lf 11611021453)) (node (lf 7583834157) (lf 7896017197248293535772) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610181) (lf 117659421818926) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523735087) (lf 13153894427) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670547) (lf 95668450951214) (lf 118758262374436) (lf 117108525670547)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 123157516910646) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 1130534360702631992) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10551960965571011592206) (lf 7084252365015470014480) (lf 9002758795676143108132) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 954858784151683112) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 137997836312584) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 6124958618387998687240) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 1153052355618258952) (lf 4765048839)) (node (lf 3020201997) (lf 1080943083862753296) (lf 1108013059601662032) (lf 3020201997)) (node (lf 1925323) (lf 1080958476085690412) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040680) (lf 1130531059349127182) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 17181081620) (lf 96216999387275)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9297978767246163886132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 16510050422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659591) (lf 954863187500105782) (lf 108863999754296) (lf 5838659591)) (node (lf 3825639465) (lf 8264961087021922041886) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 8855401031261475225664) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131228) (lf 1107993270875504708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 783705503087001616) (lf 140748629082150) (lf 1368227)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130504670667014152) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 108860778528776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899282953) (lf 3277173) (lf 8707908114877520871436) (lf 4899282953)) (node (lf 3154468903) (lf 711654511487467548) (lf 1153056760107286632) (lf 3154468903)) (node (lf 7449747527) (lf 9298239971626505338924) (lf 7449747527) (lf 7449747527)) (node (lf 16040943787) (lf 891797948303196180) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 810734798842003486) (lf 91269531746326) (lf 1140973577)) (node (lf 134702322573461) (lf 117658213859356) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 8265096207105371308084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1071946881670430756) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 14228414548) (lf 118760544075846) (lf 1543675913)) (node (lf 1564861) (lf 86869874901022) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1080981565829988424) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 138004279394384) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8412526040113556504708) (lf 8855211853688846254096) (lf 8781541992974418231352) (lf 8412526040113556504708)) (node (lf 565315) (lf 1008922871206674472) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd260318088868f0d1c1c48348a7e71854337537583aa4dd29f4c1d727d14fc613e86caa7df075c18f822f04164e64332442d8a1a10b29f6c00b000e05d29f5c00702ed4fa6318805b0415109e2048426863301b4215431586320e0418a53e78af616942e1530d80e64c329f2c50b084d05f60be8cef076230d20bec3a707420e8c620417982fa00440bc435b86b64f7a9f1d1b322920bbc86f53e183ba00fc0fb53df86c233b2865d0cb21ae458c0c09108a1974f7c869818921954f7e0c7818322011cae08f814a8e4b1cac2f18724a55f005c05892aea7bb15fc9edc76d0b8d1f8e43c87e2a7b318bc33153d78c4a07fa9eac6790d8d4f4e04880c8a7a31bfc3108722a79f1b3c37841cf870a0dfc2d381ce866f0cdc198839ca79b0f941a053cb823e05da9e4c5df0bc21b1a9e3c7ff10c94f1608f8150a787051c18953c1812203ba3a2c74f0ef11d063a085eb0e894b1e0d092c70ad54efe09f93be843b077c327821c8b970f8499445c98b96153c2e44327864e228c3fac88b0fe94efe2c381b6a77b1cfc39e833f0a2d06e60cf81b8a777169c2e153b989621c1a43ec88f10f94ede04880eca76b0784126801ca7670c7c10553b187c20fca9d7c0130bf54eb6200805f084521fe439887ea7570b641ce53a9808a05329d3c1df0c9617ea9d2c6cd0f2d12e6093850309714e8e08b808aa743133c9c747cf81021f3c9cfc88f0f314e7643087eb910a1faa9cdc66104124e66366885ca72f22343f353958022005c076539388aa10ec6f3539184960a5a7a1cf4305d23a3a9a3c3b7268d20b6445882ca71f101c9c6c03b08391c162fd87510e0a15aa449c49915191e2e449878b271721242da441387fe104a40bc88d102d4e269c49155043e45029c4c237045644da9c3c5570ad211ca9c2c31f17b907ae0ea81eaa707018c0425381852e1b229bfc63f0cd14df60ef864b0bf6005410d47018ea21c029bdc2f907394de61ff8603088e104a9bbc7a30fa11c06380856aa6eb0ba4302802f03d94dce301844b0cc54dc638e8760a6df047c0a6536d833a0f540ad81c0a6d706741ec80d903854da638c87130bf54d9e4278851100d07360d081cc8f0b13fc3b1c78d0f890ff62c4876282ab126435b9268829f053c005815487f7077401c8623061207f2046c3fd06fe0fea045c08d000e022a3c1c0050f0a1e0a217c071085d4d962db876b0f5f2274423451391161eba217c4090a261934217466d8c3219b29b1c1df0672086a9b0c6db0c5619929afc60503d54d7626d8536a6b7142c21653598c8a086a9abc097051603aa9aac2e107394d4e2c18476a6a30b641a1534f808a05429a6c11f02f54d2e20381dd008e00729a4c4af0ad54d1e12582709cc73994731856a902721144095345911e1f3a3a1c6ff0e854d0e1738366a683190c99f483b82420e723ebc043061a05423c4c7890fad026e0d2809a8f8320ec3e04429881210a299fc40908554cf6324865105314cd62049334a65f4cbc3e0533b8d6a0a7299cc48f254b1e3c3e34821a54a208299bc6790d894cd6328842aa667077c10e5331823e05d23dec5810f79207e40f932f913e211a996c145027e0072995c5f10e454ca6125829ca64f160c2705325881210ba991d3090b6d4c862048651085d4c1e0cf9306a63f077c328821ca63b0ee41fc531b895e139a3d1c8850f454c661dd83f8a60b067c9825317913e207a436c88510d94c562be8472a62715fc1e093118e9e1d8a987c88f101d4c36328821a906b227c41a530b8f6e21223c7c78f10414c2694d88489077227c448483990a220ea3c6c78d10714bd60cf92f4a60f162c982c3b903714c0e40988450fa94c062c48478a5ff0edc96a52898b164a2297ec7f311161ee297ac58d25e94bee407888f10bd4be60d081a501d94bde16482b314114bd61e381b8a5e719e435952f18fe6222c44b52ef84960a62339c6410cd119c633885df0ce54bb62f585f10d894bae2ef85e10d894ba63c88898a5cf027434192d4a5cb0f745ad52e38292106c27452bd875e4af2970c89d11214b7e3a5859f0d6e1d9a96ec3b707e54b6e1a5839105414b6606181b8a5af07840f1839ca5ab092c13b52d38fb2223440652b3a566291415e8c5ea5a311842b552cf8e9e0f143588764a55b1d2495652cd80d203b2965d2b107d94b2640187b7912a1eda963c12703994b1640187f1912a1fc2961c40b081a15aa13cc0c503e209e2960c2f525714afe095870909c54af62bc86870eb14aee16c92b984960ef41ce52b7833615e40d552b582560652959c2bf059227e2958d29b10054abe0dc81b5077e0542956c5790ead4aae30a8668a553188420e52958f9a1b3644687d88d971b2c2f486cc9013033c94a40f3a13e03c6078800f01e51e4e3c98808a54f1d2c2cf876aa54b21e445247e590f21f92951c11f00394a860628276a53f06840e7529d895e138a94dc89511254a563a59294a533200494bc89f0f814a562d0819d0d6e0f743b581c32527229c3e4c8510f91227644f889ca523027413b4795913a22943ca878f112220843ac854309214a3e1da83f2a51b0ef4139528b913a227c4005289833e031c3dec3c303711e463c887bca50f1264942c5930b6d06de0cf81b6a507066c2b983a503554a060ce8597079e07022ddc45f08e116e62dd853f0b71) (ReplayFast.packedGroup 6 0x19ca5ac03b011152ce0328089006a4e8aa58c37f069552be89e8481292e44eaa56c6410cdd52ae31f866ea9530ee40db54a787c60722a52c3e70391528e16d8128a94301940434887910e471c11591b6a93f162c0da549d8ac211ca411c55b0b85199e41188108ccb199c2e68664a937169c0e54783823a00a40478782a9331374954549780ce10a243cc06710f127a624989e8a92b118404d54939de63bd42b552db87ca4b6a853d0a90862429aa48c0630692002c0bd817707ce00ec01a929f0a9e156c23952fba5f64fbaa47d39927dd504e9f786030062217c9878414a813180432f53f780ae0a043188208a7df180c33053bd8c924c92855d0ab087642a29d9d0ab088e429a9cdd409282d4dc68568670a6bf1bb433852e38152007296cd2eb26fd4af69769478a15b1dcc046489f91424a6c420489587ce223e2d3929e911b16040da488b890211fc85648878482089c8dd48858c96086243cc64326491e563a4879490e7193c9de48678c624fba42dc6312735216631893b290af0134a09463980be18e21adc3eb06b521460ea935e909f1d3c9b848458b064b8a0d5c19b0355070e0ce81c29087162c96c475b8e921d6a0f7c1d503dd07a60ea81e883db07540f641ad833606b20d7c19b035d06a60cd81a888230ffc208441787fe105a0e2c19d038907060ce81c0837f06740df420d83ae0832102c1d70409108e20084228413075c104420783ae081a3b4c74b0ed11d9e3a5876690831d2495e47578e921d5a3acc7490eb11dae3a5876a9017112c9fb47cb90161f2a3dfc80b0f7d1ece40587b28f53202c3d4483190a2213a3ffc85110611ec642887b08f0f1ffc3c3479d8ffe1e7240dc845103519de43c8676903b21e440e47a790f21e9a3f9c88b0fe51fee44a87fa8f0322543c047fd913e1ff216bc87305ad20fe43988869047221441147f9911e1fe23d0c88f0f41001644680048cef219c33b45dd90b61772413c8590bb9209642b85dc8a9b210c2a647fd907e15323fdc8410a9912b641384ac8ff32094256437d8ffa0df23f6c7fb06f91e063fc837c85af1fb416b40058f0200123c3c78700094ff63ae861b27f952362f886b2a893067ca24548b8c92109a9f3c53327cd505e02f94168633102418c53d783ba4f5a9dcc751277112e620684b887fb1d3c1fe536b8b424daa9bac23b26e952261f092dc8cdb1914336535780d64d5a3dec19f0f7904a60d181288e0f1d44383425583c2095210cc1df0431085e0ef82168367067c0d941b5833e06d20ddc19f037507fe0ee81fe83fb07740fe41f983ba07e20fdc1dd03f508560ef82148d031d4c34047618e9e1d823afc74f0ebd0b960f182e483ef07740fb41cb8342072a0e8c1a103a107260d081c88ecb1d3c3b252ad87664ab2a0ac06f28294c7e039931ea59f162496754878da21b12a38c0dd003909ee225947084eb09d41c1827aa7ef00c49fb539b84564e6aa42c649267d520e1018ad0a5770f9495d54818c961bac362547f85ce05423f0c7ff0fc151f62308476a8f70cb41ce54798c8e1cf29cdc1d705061b6c9cd5477a7321982a3ac03b069151ce04c80eea8e300c49b992fb27ed4ece11793b32732198a957c58b255d509e0ef9426a7cb19349f2546f909220ae44a882aa7ef0ffc30193f6a8cf1004a3347438c9e0cec3a1546d80e64c8220ac3ff082951ae30086628417075c105546981f20202986c1df2619519e2778422a7ff075c9ff546589b214e2986c3392619504e3189412812b02542b5546380da4c92a30c6030c561b6c330545f820a0202a13c64f284d4f1e3ce93c70cc151769e3879ca8b71f842ee87ff10b510b6038842c89a313442b554598b06138aa2bc64308571024033842aa6cb16549b2486b911e21aa3d2c88d0f4951563ec82cca72f075c9cb5453806e0222a28c61728331364a0c47f7913e1fdc1be542f8c8650baa09c1d70452504aa27c6ff0e79513601b8084a897077c98648898e6e22243f0535989b614f2274c1df26b11396272855109d11076203841ca893161c0da54478ac2156c28a544587220a5a9cbc209059e1f669cb87d8a8870e0c14b54418c8a50aaa1fc30b09b61c9a17bc30305ee0e729d9c1d7276550f633a868ca8770c2c0a7543989d61d02216c643081210b2a1bc5ed0bde0072a1ac32f073950ce13e80ee8c7310041928639282e5026a04881aa86311ac232856aa85f185c334535b881219049ad53d58dd24f52444c7ff1111215644788550bb9220635d8db88437077c10d487b8e6e21ec4468880a85b190ca15c6170cdd50a60eb8051276718ec9d954278676086aa12c3ff004e1052a11c6e90c7e1b22a10c6e9266d50662039418a83f1ba4364541d8f6e1f0a9cfc2530739203e9cf880ea837075c31d832504155066022841ca82f075c31e820aa82b19149b1541385020822a08c27d01e9503e01e936e90cb21943f0540d800e005431084d70839502e26c814ca81321143ef54078ab611c2a02c5f10d8d500e2f886cea8031424281856aa7ff0a0c10453fd8d6617c439053fb87fe183425f8414a71b297435b8a628a3b10249c6451b8a36156428e533580e64cd29fcc4af0a314fde2608414a7eb188426b938ea553101c95453e9864a4fa2432c7ff10ca197a83bc025004241da31cc63909f2108a3cdc8450f35)) (q (ReplayFast.packedGroup 6 0x2142b1cd34510be197ab1bc15d037d213e2c283c1109d07e618481f88d431a5435085faac6b15c49658758ac6707840ef8296ac63161c04c80910ad60e1c0dc562f8ae6563ab16d2f5007a46f2b15c16902de0072b14c51b0a3e12bc29e5627880e102c23846938d3e1a4c2fd56258e2a1c6c2fd562387ce16a40b881ccac4316442ca8d64ac3f17ac2ef8726ac3b15ccb02561b87ce05b40e456198ae6581498585b4ac2f126c2c996158ae6581498585b6ac27033c24d81c32c234cbc2dc47a98f52214ab07c1bb293211d2b06c0c30375582e2b0855b0a3158260e19607a65e16d2b02c3af013e06b2911d223207e10dc91c56038862112480b5601878e1d82afdc4ab0a4a13220e2c3dd038957762c695dca37b1634afd429f9ffa474c11891bc85370a7c1c5829aabff1a9423855fd817a4bd2afdc3c7036d57e605e81b4842f193c10b55f7896e04a2988c3bb262157d61dd877107f157ce0358214abb3576444b55f18d7257be1ee85a30ed51e5635b87952b7557b630f81faab5b04acad655eb841e0da2af4c25905e1579e19c806f266157961da9586838b4a4c0e2533b81964ceaaf1c61f03f117162bd85c4abc3188c30f8764abbf02f498355dd878e4c42aedc5a50b8d576641684c8a79b083c9e646978d461a5c2fd55d787a21da2addc59f2b7557561d6870d0ead13fe41c84feab4b0f14ad255d38afa170a055c0b7015557462d083dd2b75573e35c876a815702ac00e55cd85b20c4aae5c55b08ed572630e841cab8f158423b52f1875a4bc43ab55a58afe5692adcc3c32b71571644e876aab8702fc23b55c1896604a2adfc20f01c60a5aadec7bf106556963b695a4ab771adc3b555b98b0255daadbc2710c3e07f2adac3b30af21a0c3ac55b3876e561aad8c4af0a2d56be05d92f4ab5b1c2418955ab904611daad4c06b0039569e03080f4ab4b1a9c98855a3913220c42d855a18d52567e05f8276a54b4a94248557f87d255faacec3dd0ed2566e94981c2ab33193421355978ee236daacac68304ed564e35f876aab231cd46d2558f826606aa978d2f105e556363b588210921562e1c88272ab13051c0db558787c20fe2ac2c3e10539560e2c094a8ab031cd43b445c58b4a1712abfc0e5111d171629985c4aafb039414e557b8072022241cc839114d55e631181f8aaef02ec0dc47ad8f6e1eb2abac3df06c64a3aab9c04303ed55c61ee81c50ed255be0ab872d068955b63c7848eaad71604982556981b22f12ab3c581037155960388428aac71e9c3e355618c22541aaafc2332ab1557630c955b807207eaa6ec11f007a5372aacc0332a464c0c9fd52a380d24a8aaabc63d04115556a8381050f9d4cce03593328faf136c3eb55538dca1992aa8c025020a1f3ca9f554f8b520732aa6d333052605c407a554b8c621814aa4c6e50cc1551e0369484a14f130c853488580d62212aa2c3b907e550162f59404aa8700fc0fd55318c4a54c2a94c0432a5151fe308947e8e0716a494f42e58e060b929b1c06f26c555060218623061a07f2a9fc6052a0d54f604094f38f3653caa9dc80307d954e63178443004a18149e355378cfe0952a9ac5f10bc21c9aa99c6050c561b6ca7b9506a8d300840269468a64314349905531808e10729e3d3c7010154be28285010ad554b63018412a9d7011ca755499808a5262a95c60f2a0d4ffe31b93feaa531864a93c30703f9548e1759522aa4b01c49a055238c1e07b2a90c61108251a0622f8680aa3f0b641a2551d8c860c62a8dc081274a0822a8cc6190cdd545e321866eaa2b01bca7555138ca20862a88c2e703dd543e0328088aa1b1b9421d8660aa1700143cf80a2a86701840878091286554260878084aa0f00ac12f81eaaa0b188c0fe54f5806610d4a7a81ecaa070b641f28344a73b0b349ce8664aa03153c28c54ff8bbe4cfaa7ec3bd25a953ee05f8474a9f318640fd54f7a68a217c33054f5a68a217c9ec54f390c61992a78c5590b851306019861109820ba4a77c8150f1207b2260c4c1082953b62778439084553ae3228619043608640fe92bb03f553a631281fca9cf056400249d5948205744ea54e5876e0fcc1c58276a9c718940fd54e1807207daa6fc03b010d2f7e1a68347063a2f7aa6ec4db02a1536e1df858b036d536633094d790be4c3c209547f806610540f684bb28fd523e318948e88f718c4118820888eb11d42a9847aa95f1b34a199417002e52baa19c63d00be1b34a198208a8e31aa437853338526192c9995467823e51c49e548858526221297dd2fb211d13561f3834489a31354268467d80ba519a135c26b0cfa024a1fac3df07e953562da87fb1091534e16c830ea9a3193c10c54cf8a4e2952a66c2e12771532e12985faa993090489c54c78cfe024e0498254a98b0f8c1fc54c38a4e3692a60c63f284152fe3d280daa97b4aec1b554bb8f6e4a0aa5cc3830371523e9fb86e5291d52ce2be8470a95f0c6c0bd4d2fa96634baa48c1410251423e01693789a5f423c69784812279429e30684149a5f429c43c913a96b72d6c5bb815b1a5d2d6e0b0815d16b5429e853908ea157058421150a7a27a52448539497295e4e2485594a5276552be2409116a7672fcc0ae8b1ca1572fcc0b08bdca1530a0410450a7a95e44f485588792152429ca15863f111542ae85593b3296f) (q (ReplayFast.packedGroup 6 0x59ac70e8f4728a24d2c73f9493046a097c05381e928763dba0f4c1a503421b74b2b82cd2822394a053c0210fd21e849a280a7026607a2717c15327f6203ca178e1d2c7a184c23f943b1c5d50bea179487046a0e141cb81e504e22ea2a43c15327f6203cb1e85690abe155c2b295e72926184c23f9486a85f097cb1e815327f6203c309942f08fe579ca43ceff28771ba49bf542f84be15a40d18557034a55347794f9d9d4605fc73f480f8ad2068c2ab81a51c523e7412f880e9f3b38a46f78f7d1ed23c142b481a30aae06947ce880faa9a3be2208c80f08213e76029843d004206940d0823508fe0204aaa8f9d0f3217343d096711cba592407a82931e394fee0a993411da93a1674281911cf14dde78a84491e194dce7c184491eb14cae374942ea643122c72450778532593270dc021004e386a7c9cec1086e3b12756c385071a0fca6f4ca0f1b8a27dc1548a369b8b0a9415989fe941f27c46e28a0e9bc34cac3594dc5857e281a6e0d377014522d601280211c1d054e7568153034606946f0934b116a37046ea8de904be00ac11b953f08761f446f287a32a8e59c46e248b5870a0e5c0d281a302a637849a582711d5a068422b824308aa110c7828f791c4241dc89e8f6103aa097ca9f9547277a1f3408a8e570a1a22d44e7808f009a539c7534ead82a6068c0d28ead269637866f0844f08aa3d2a6f0cde9088e3782756c153034a06847568dc11bea37546f486db04be08dca9f81090fa21facb2b82cd1b8a09f408d80ea9d5b068c0d284570486113c22a84431e0a3d2c7bc8e211f0644f47b084070db6097ca9f87d10fd60b341418f1503be4c8400e8ea7008a05fc7414dcdac7254fa6e4cf9328c23d3a0a9cdd10486054c782943b1c4a38843728ead27f6383c302802526e61e6c43186610c5218b46e68dc8a87715a42ab81a5034655346e88f050486054caa896591d6654fca9995390faa50ec3cd86e5290e3e0aaa8c021048606940d0862f00a6554489e847f09023bfc722964901ea0a4c7735659848615a42af85570aca524caa8953300a201347b78f11110a394aaf3c5690346155c0d2954da69611caa9cc2432aa254cc028804d1f263c64b338e5aa90f0084a34808100a2013cb3d8e9b2cce38f2a1dc24304be54fcaa887d1009a013c3f582cd04fa59ecb268e3ca6e702040279372a7f7090c7568409034606940ee801d008638140bf9373acf63822756c1a3034a3874756862f00a64d2c70d80272cb24fba782c10b020a3882756ce0f1c3a37f602995389bf302040298ec49bbb046c97c4dcd8a164c923a1c2372a7d1996285874282a7068c0d281531b9a37046f0934b1baa08dca9f934510be06940d1934b1baa08dc33286e51bd1373676082430346067c0d2934b1b9a383c30280251bba217c9a281ed05ce061c0c68e091c0a01143954ddd8cca1b947104dcd9b9a04140d281a32696090c6ee879b10c61994372913c9bbb00840d181a1010206440c380511dd63a5cb2e8ee69b9b0414010824304be54fcaa887d100061e8c0514dc9848638dc78295512a6601440268faf1e56599c733415382a658f232ec0530845054e0a982430cba1e643cd930f10c61994b3f93728cbb054c12194870c061974987885f0cca51849b9967927b21b4431486311b92373470e8f6f1eea3c44a34833b2666394a6e6c5210abe15940d293251b9a3cac28c8faf1c6e5534a348e669b9b10bc99b81871d59372699b8f3c8cbb090c0138603101610549fd84bb1d76372408280810cba01440cf8f27287639d232ec65d1b93067c702943b1c6519760cf81a1020a02040c380530cba579c0a7830b1d61197673f930d1cd5054ea4386031b8237740168153046e08ac6ea8dd90cba202c9fd8dc92a8237e232ed4271bfa18b4290855f0aca2034987881710be197436d8df50c964d8c6e685190cfa4c946f2415382a618b43188dfd284e37620a9c02d0c06068c0cf866304f6217c6e4930f268a10549fd9561097637e46ea830b0086054aa43c6030346067c12094870cc609ec42f930f268a06446e08dc9005a558420a93fb1baa12ec6fc8043061a054aa43c2410c5218acb41885f2d02199433c9486ad0718c43178241034606949879345101606446e08de51bb23724ab081df1baa010c204801cad0306446fa567f8c5618a430186d12cfe4cdc6fa567f804e104ab3ec679274d59ee0d181a10a1a05dab3cc62d0cc559de0f88270a86f068c0d29436aceb0e5c1c681a5034218fc322829901e92f26374866885d30ba418f8bc8ace71b4c32f5671811e03ec05153c780a61b842ff8243088618bc9e3566f8dc23b52b36c4552a8e3da2b35d66b1ec2114c7b2566b887a11047bc56698826203c0405667834a068414980f4accb1e840515663a68a1fa2b30c33927d9597e0d181a1031605fc7758e972cbb0ce40ba565b8b2e5822b2cd45d0101595e14280fb059959563228218aca70a0c31b8051059a1f641045651aca20a141408f22aca315a42af85570aca3924b27c2831cc559360d281a101e9592e78682811c9d59160d181a52c8959260d281a101ea4be413e80f72a35591e9d28080ac8b07ec0ee85e50039590e1e783ecac83590410f82351bb1590677382291ba958feb1f823704563b9ab1fcef9043e3c72b1ec5690aae11dab1dc23729ee) (ReplayFast.packedGroup 6 0x38a476c4e1382a63b6402980810f321e6c98788631d5654b47094eab82a63b6423f94611c6f11b47a54e3383be3b640d181a5003e009c7098e290916382c035801d080e11fc7a54e2988da3d1a709c46d1eb1382e2368e4e9237382c3648edb00a23b6442d860308da246c7a54e0b8d92054c76c8f111e461b6c6fe81e91dcd1b2677c86c91c13029c1cb838d00d60a64a1d46c99c263b6433c80a71df201a40358f0902a638cc7058e091ed23c7475586390d923e8a704cf091df238cc05380690096001c72281531c521f7c3cd881b0102386c01080231c3a38247028f8d0c5e19f47124e2982a63c2477c8e131c66382c76c8679014e01a403586c91c523c4475193e91ee938a60538ef900d201ac0258e4502a650bc3728f151d4e18e47c44e0b814e01ac025827d01c638a47b48f111c1611ea714c0a70096391471b8e291e3a008431e951a9c6f029c0258e451c6e1b944f54e0b814e012c72287df0f3602040108e0a9c6f388478a80212c8e11ea719d5131efa110c7b04e13814e3be4034806b1e12012c72281530da25904b2294872c7e09f4a3481531c8a029c0258f091df201ac03486d1290e592c7148e131c6e18bc23d86ff0d9a38cc42e86010cc1592e053804b1c8a054c01080810f2e1b340538ef900d6012c76a847b1d6d59160538013002a1a8476c56418da2054c323942f1ed238747888ea31ec23dd401084552c8e4fa2a17c1531c6e0084b20942f1e3a3aac31c8fa2ac83110ca9e4e379c5238247098e37088618e2b1fcef9287701dca1d54879ed238747b0802108aa54f2a34c443285f10f47be4ef980ee3be2991cf1d1e46518478640059cae3a9c7108f1526460084047828100094c8ea348e0a9e1301dc7844f4fa6461d62784c0a700da3be60a981151e9d3a5e78a82811cad054e76c8e9702a63d4c77c81e9014e01cc72ece9702a63be40f480a71ea601ac1218e5d1ed212047be4ef9848608d477c415382a6374274bcf0902a63a5c0f48dd1014e01bc03880692982521ca17848b04523c42a17c2291c913c2674b81e9014e054c1cb838d03423c2432186450c7e01d414c942e9e133a5c0f480a7000e53e430986a90cd507a601f81e89d2f054cb2086451d2e222c7004e9782a6590411a86451e12222e309888a9bab3a5c6ea8deeac7b00f40894e979d2e3c741118ef89d2f08c411e8ee69bab37641128dd483d3187c13781fa82a758f475b80651d2e029c0a981e8ac7b3a5c1138ebaabcf1904a15553fa5f24a5608780a69d2f54fcaf3806500c63a6c115821f1d563a5c94a955cabcf029cab0c0350111054e1378152aa7f54fcaaac007006a029a717c1a3034a38baaa8c1a3034a17cc2fa801caa7f54fc0ab8385071a0e4c04480652c7e184ca56867106961bbc1fc836aaa9b1aa4064553f8c3e07ec13780a700ca4a547d046c98c8e1b2294ac6a90ce1001600287968f9f4a540f547a5834606940ef8073003908163e781ea82c715a40cf8557034a0324020847081b7088c040400583ae1e943668209040a036c2eb8163000954e62d181c2aa2710f4b3646678cce104aa7bcf8327fe3c52a73c57907661d62a43c2291e45515694c83eca8770684a17c11b01e1508e5de80d9163950468478483281712047b753fb80e6544a847c5690abe155c2b28e571cc611fc7294ea98a52057475450779ba2090c76a4fa19daa08ac75b4f8d8346067ca054f538452090c78e4f4f9c8a27b26e6c6311b993c163a1966305993bce1408ba29d0f0a0ca2a93fe9c8b029c70580fb020a39040308dd09c0700cc3088e032ac1383e7228e0f086a112c7b24e459e8e3d4c21f8f4e9c1f383c7b44e2f8bca179c00e4e0f88663e32701d303082537763a1860529ed249e21d84471e8d246e7a3847f1eb1054e01c9644814f054c05385690aae077c48d847291171bbc33541e99d6608cc75d415382a607a23eac5690abe155c2b28e1d04be524a0f4c1e9072e579c76480a72c7a0e3414b888b124e594449f8ddd0056097c6f287430fa21f543d188131c06423cb254e03ace2394c01d8df5a86e4cfa6f2ce5d05023c726eecee70502391249fc6792845249e445838d072e0a5c0f483852bce09c449f85ef124e097c99f8ef2927f029c9c3891b83460694203803b0039222e1c68397052e07a4af380a71c3a384c7018e0f043e0a0420481a3034a222c48f801c911715a42ab803b08e507a6764815303d2120470141e9872e054c2b481e9070a579c1388ec9014e58f42ab8473071a0e5c14b888b0346069401d9437003a17d449f9651283e58fc48d49298902390248dc91b04be1204722488b834606942188bc9007650dc00e85f51252507cb28892704be222a5e4c4811c9d054e1c283972bce09c405385690aae382c48e8bc908e658fc01d8eb304be054a494c385072610ec21c95c91df23e3426b84d904be3e84743831705de24a25e4d63d0c2659d45e4491d872e0e3483b41e98ad2155c203847282a7068c0d2891b123a0072053c397071a06940d093fb014e3d840f48f8302a60a6407a880f8916395a10cc2eb1749054e0a993fb101e19140f48397071a08646ee829c8f433a0c0bf8ea6814f029c9fd8de503d211fc6fa41e9ac7a054c9fd94c1101d029eb1e815327f6203c30985690346157c2ab8565034a3c14717843d0892)))) (q (q (ReplayFast.packedGroup 6 0x3b244948ec4901739144ef401f803e19c23d2c7a50ad2157c2ab85651f063dbc2408e628f4b0e5c1c6829910151e860028dd08d9300cc30881ea82eb067c0d2954c803f3b643778ee2800b3b641cb81a3071a069403b8175003e001436487a103be1914a1087a51f26101c236801d00d60a7408a880a8f433b640ba94c1000a1b24b358ed9000a1b243d28397071a0a640ba80771f2611b4a2880a71016045403487a1087a3e72405c1a101e25044847848b1ec11e967b7843d1f051b2600f81751db20e5c1c684090f4a202c053806d052e1b24b28838d072e0a5c03b81151c8a2842407c06d25f1202e0028ed908da102400f87a5072e068c1c681a5101601b4aa3937726e6007414c82831289202e76c8409003e1e940ba8397071a0a5c36480051db211b49b98ec90892120c7274005800a202c762433f872e0e349c04005800a007c0a98ed908121e942368811067e4be407b8df91d8210243d281a5034600740ee880f004e02043cc930f2c921734209433f8812007c3d2833f00a20134724433f871a102400f87a5072e0a5c0d281a3102200740ee9551000a05d476c846d0c86054ca0f833e902300140ba8ed908da102400f87a502a60e5c1c6804b00da0a5c36481e9067d1b2632193d4867f0cfc36488111e9653dc01396468d933bfc3648f589023203c9ff87df0f36020424180271c9d203e7738f0d0d93009436440059016007c0a980a71c8a203c02580151ec21e94038806d0009203e9c380a7002a391400f8ed902ea01dc1cb838d101e1e940368297022a28249959650901f029c0258e45101605d40a98ed91c3a530401080810f2e1b340258f6f27fe3c440359410901705d440580210046203c70d88b51c0a5144a948e250322385a407ced91236202e6e4880f083e007c0a988111016423ca08848b1f05202e76c81e903be068c0d281a100d64edc00e80f7080e202c029815301021e649878f4b2a4244f2408c053072e0e340d08299102203c407b80810f2e1b3440c4811883e423ca0888111e2903ae0d281a1052601ac075433f82160cfa6e4c17529823b6248ec015275d203e76c8175298238242b4855f0aae15944078e6309023e0a407c47f101d215e03b811a90333b6c9ff8eb6843b104c98181ea803f087400f8ec51d92202e23f8eda803f05d400f864528423b6200fc01f043a3b640ba94c1000e3c44791891d2641007e10e8ed902ea054c40594c10402007c003891d211e2046028820101fe02043cb86cd27fe502ca7b480b800e029c0208f928d9302043cc930f2a41199613e93d4843b08740ba4423826e04d44dd421d800e4d020baced90d9205d476a8455089e38da0c6c1dd007e00720baced50d923b640c68175004e38da0bac6c9031a20640c6817502a60874332804b00da108c78a4665843a063478a805102a618c4b2484239cae03fcb238856859f03fc040421d831a05d420486c900e61e9401e821d01ee03fc16792f91c750b3e21184090f4a00fc039860302a63e0c167862b0db6217ca0993451c65108e0399667067f03fc72b421d82a605d4364818d1db2384c20487a5007a00fc3018e6700e6020410e9667059f51847c1421d809a395a0c6c1750d92054c2118e0b000e010401e803f031a042c372833f2cce38a43018e6728c24fbc77f8e8b0c5a062c7d78f3d0676087413e8665102220543f58789059e07b41f593428ccb5184853880b1f5a19946e44e67800e068442f8863261e4d143cd84150102013c7198e6b2cc259ec7424e339c66597a714c1a11dde39f43028f590c56198442f934526ea05fc79796611d410cfe3728041021600fc01e840902a63b6419f8eef1cfa393c302804d01021e643cd934510c607b433082ef0c5a18ac7ae8f5f1c523d6219fc6e50216054c9bc81a1102a4c3c3ce885f01024fbc026804f0c5a38f4733833f27d938ce09b81ec9c5319e437f861b274d063608586c91c1600f4003842302ea054c714808100a2013c73a8e9b2cf6063478c4e298d92382c01f803d00820034211817502a61e6c4318e291c661e6c4318799261e10240a98ed91e1a4c8c73a86e50cf2192485393ef1e4e18b430d8f2b0dfe17ea719c1530f36218caa54e299dde3b9c30186e50c621982705c42302ea102436481531db2068c0d287a508da042c7148e3301021e643cb930f0d9a4de47778f0d03ba215c00e806d1c1538ce0d181a50096014400e81dd1dcd38a63648423021605d420487a502a638a476c846d02a61e643cd930f10c64de4aa58f0c9c5302046fcc0511d6d108e364891b1db105d63648ed902ea108c48dc02708da3b0240cce371db1108e0a98ed9033e069421188191c5203dc0648df904ae09bc40a891b227938a640c81531db23d8402980811c271e649878df9aa5a38da40cc153021620643cc8df890334c3c40c93791d8120662368ed888473b640a98007008200f401f80b908464c3ca968f471c6e3bbc08586e51bf9108e70981a303421e6440c808101fe3b14317842309d64be40bb8e3b02fe38f2709c1a50342014c028804d1e22394c14980ea92371e2442841758d9205d40858f831db238dc0a9802728c2180ca6b41758d92054c0d1819f0342246c7198e131ede38a4a30860310be218c987879b082a020425d804b009e3a8c0ba83391e62062ca078e7e9c53) (q (ReplayFast.packedGroup 6 0x1de48b5552d8e8a3b92348c24b07821a9c3b2830904e51a3e3968e528b9f1a442e7868eaa431df41e089d4aa271aa413a550da2ce44e4132906a87fb1a941fe54f98586303aa7bc59f2b2553d61e78f88a9db3d9445454e3a66a146aa6bd44b0a35532e3bc86f6a91f4a4c0e054879ca655bc0e0547f83c64d0aa3bc6a929f94ceeaf7933b2a7151a69748dc8a8c34a6c3db85791b921d6404e868329f950ee2a795caa86f1d4c127839ca11f168c8474e3b9c763d92a17c061010d508e06381b2a84315e43ac42d385a61fdaa0fc3d90385504e94d8758a823068c16d92b8a81f15e41d9940f03554dde07493768287050cb06540fa5d24ab2a05d29f01223ef29fbcda30a4a36529f7c72106254fa609e814300394f963908314a7af0d5c69f53d58e124f0e1df93c2a76758ac0e653af88c23ef29c3c16103294e0604e8dc8a6f30e441c18397255d4dde073801ca6eb0734963817aa6e70b74383536586220c4c02181fa8f631ec4403534385b60072995c1f304e54c8e1de92b925ae0b742fd4e3380ca38ca990c1e9062d4c0e3848316a5f704f400e52f985860af45d752e5853242a414e52c1a31a44f41129150a55f4b5ca65839ca52b0f3c1e58b5ea16300fca7c50a980d6086a853c2dd0739423e06681c29efb0ef47be4fc583e609d27dfd45526d93ef60e6929f1f5f01a40774fad802e05ea7d1c2c305622f0a7cec06504293e4e12583bd000a4b041384f8d812e09527c4c0cf0b42070a7c1c1f104e93df61398f7985ea0e727bac71110fe209a7b7c14703753da616182c91819398e2c38e629ecb1e4c1f64f618786031c13b4f5f8786031c96a4e9b877e3a6a7aec56108e13d661de8147018e06ea7a5c5792c093d1e420857925d25812385c70b10a9135616c84d49e7b0efc0db4f31877a07cc797c24b04e53cae36086c30bf53c9e2c5960e9e471d2c9b2432b886a0caa78ec19f2c613c661d396349e2b164cb094f118c2253d2786c62f2a193c2622392fa9dff111ca474ef980124aba777c3db2b9d1e8630096788c1f183c3d04dc585623712773c59d2c6d3b6e2d1959c9d9f0eacac74eab846e54ca02ec05d29d937f611e8dfc8ff3015c854474d880a1fe2256c405095919de3a6867685af076c16b4e538b46394a722c3d71c8937261d98dc89d5300cca904ea780be555a0fcc62303f13a8e2ba95d4806300c48534ea1878655da74dc5872b113a5e30c81fc9d1708ac9fb4e8588124f92421c3e3111d0bfe0cf884285cb0bfc1724e83808e538a73fc58d2c0139f602393d69ceb1d3c0cf83c70eca1aac34c856b096a17ea733c3dd252e22747334e6baba21ebc9434e678b46394c0e0872d02ae1462731c1b7037202449964e5b828a06ea72bc2852bdd394e1ee87689c9f0ecc2bc87b7253606acad692ac9c9315d409a83b3035539162cd95809c8311c423a8561013a139c09581a88b8315f42e04e3d8aee581271dc5a3252e22740e083210ed138de2ca85b49c67018414d4e29908e16d2713c5910ae616d2712c4991c2d38867138e250ad51e163c281c09c3b0e2c1bf82729c3716740ae81c09c2f149c2dc4e138b2e1d2c2db9365108e1ad494b85cb0196070a707c3d725c9382e3b793189c13169c702c7730b8d37e62da87af0ed137d614c829d012256a26f2c3bd2b160c426e4c57903592f2635482769417162c0dc49d58d620ff2494c6830de5249e39a8d8088d3118c234856a865718bc30193d9004e217c42e930f102e1054292865c86530cac1ba832885cb0484172447b80a211ea48fd30f268a51fa48dc0330c22105245ac0632699206640c8243045242c240ccfbf04563f12408cfbf043e3ef2405c15d02c22d8a3eacbc705622fba0c6c1a3034a06323d2c50b0e811e8617781ec8abf503499f4175a8ee082200fc06901e900160028dd102ea007c19fc0612529007e76c801f067e1e84033855f1eca396c2408f788abf3b6400f833f0f42019403180670abe159400f8517071a0e5c14b81530f4a3d8474b8ea709de2f023d2ced9087211447298f692982120c7b747a1aaaa029ca1b846d267e1e0e7608ecf08663b1219fc01f02a60cfcaaa81a3034a1e0c00e840910211e0e1c681df2c66247c75b82811c810cfe1cb855f071a15940d0806700ca018c14b8517177a4ecc3d24175803e05d40538e45071a01941cb8061052e1e0c19f80670abe15940318517034237943d089d50f4b3a6c1408e3c8f433a5c21d84511ec91e0e033855f0aca018c28b81a11412282c75489d0867f05d40a98ed92982029c030838d00ca0e5c14b9651101505d6aaa801f1db2157c2b288b508da05d4a1b806700ca018403185171a5e0cfc707863f0f490cfe0d2819f0192095c0a9821d103105d6aaa817501090876308821c82eb555476c81a5033e032434e817500ce0194030833f0f49007e3d0801f00ce55546fa401f800a374400f8ec51d921204a9f8e40803f555400f81531db20e5c1c681a100ca018414b87831e223d8472993f705021b9408187dd28461fac49382cd0c3a11b412b81fb0fa91e0e0308e4102a6007c1c68065072e018414b806300960684a11840102a63b6421a843b1e963c54753861d271e11b40eb93f709b238843ed87831d05007e00f8ed4916b067c0d2826f019120667a38bc91e950876019821c9023) (ReplayFast.packedGroup 6 0x5b9e94b889d290e0e4499d56e584964b9c45087c326755b8e3418474a56f1edc94d92b705da4ab2b70c3ab0aee04ec0d556df87960fb2973c3b30af21edc94d92e6a6770f7499d56dd8bbe1c8a973cdc925ce1d62b6dc24704ed5b661eb95baadaf227439695d6adab1edc0d554e9808e53a2b69c7b90fe60bc2b68c6150e455b3e44c87911d9d5b3600580110105400e2bc83b320063722b65c27704e65b2601f9504ad8f59643be56c5807e00f418756c387820ff2b60cd3f1b6a5afe39a8da2ac93592440056bd87c2382ab5dc3d12b755ae6003814cad334dbcb4c56b7853a0a6403593b6a4331d0490c56b58b460f740e056b387821c742c28764aa730f74a9c53278836052499356a187d25a82b58c58308f215842735683ad06020c01d8474a51f0fa494756a1ac8a03a403181c887df0fbcb5056af8bd619aab56c3ed25324c7ab55c3b527615aa612880b129295a9e06595d4ad4b186430a8314ad3b4be4b4e8c50ad471ad4065829aad43303c15c8c76ad3f186c359569d85722faaa76d4ed0ed55a6e0f081df0531566eaf783dd0b46566ab4cc30f2cd607eab4bc061276d4e7e3a9939ead2b17a43594323913a0c8cb49c6b52bdd0c8e3a583d5033a4a5c44e95390646032c3fb824705395a460b6816700395a3eb44806f052d5a361ea8f8886470f5c2d18e5306460702853c751214d5a2eb458baf05823032b45c2b9058e31d2b44c29d052e192c10d53498b064d227ebcfe51fb208947eb5687800e03bab42c00901053e4e7c98e7eaa6f025ca9b5683ac6e00d400780c88287162c1df8142ad0312bcb3fc46d09cd59ee25b856a83270c840c956758f8a59c62898194a5f73a6c1df819f0b160bfc77c92fb1e7959b64488758a90f168c1ee9297113a521ab35c30f0c460c4ab33c3e706854d96188861f26c9597601b814cacb316243528764ac9716243b25649913a394a29fc53f0eb158ce0b89650ac1f01049e955d58b520742ac6d2b1255955361f1929eaa7f160c238453f8a7e1daaa7cc5a902e20742a5ec3e3251d523e3c888a6a0071efcb254ff1a0063fc411d900ca5735754a478fda9f43055c0ca4f93861646f27b4d2c907d91e162ce87848f5b1eb40cc469b8aee4ae21f7c69b1f260fbc7d0874f29f21a0c00294bc9acf3da46b354f98d36092c7c983ef1f42562c1f2836a9acf2fac1638d66a7af16348de830b0ec94df62cf958ca6c74f5cb198beaa5cb15dc1d292b9826a06aa7c9c3ef1f421d3c07b869b1f264ae497292bb1d76374411f953f17d54b9607b869b1f264ae41f792e527ae3f6c0859160a5cb2facb078d24a573092c9b18fa380c2019414b4f938d360e241f483e529f20fbc07b8beb1a4a55345b642fd87220bf4139469b87de1a6a356d53f1ad11a6e7d18beb055a32721f7cc0f1f4259641f783e10496562c34d86ad0d0656cc3b783630e9e054c95c964905ba3e4c9bf937d27113e4e7d0965907de0f84125958b0d06054c3a78f932b661dbc1b180f70532172c972806b2c6e599aac5c74f077a3df4139855706121d921f7cc0f07de562ab24c3bd05ea59221f7c3ef1c163e82ab7c1352bf50fbeb2c8fa1077a0fbc4ea54c1877a07c4ab7532b8bda17cc36252e58496191497283bd26fe5304995564d87c60fdab19c3591a7d573e2d4816f03a156763b783fcab170ab41638cc49f4353e47d0963307c235a2aa6c07902b60d64880954d1fb5523e121822923ad5186b2687c4a1530ecc95b507787ba168ca4795ee9f43573cb2c96330496562cb2c8fa12c66092c07b9077042619149b18c0f00f23744b2e5077877a58cc854965907f20d8c7d081df049636cc10d92e5002a0194a3087752b3a1bb483b50a9ac663e84b2c81a106c6092c07b8c0f2152084c32293632ccf01e4b2ecdd31fca4ae411b82f51fad4d8e1de96372cb942a69b190a903913e861de8fa107f158fe21a902e9f4359641b1963f2c66092c14b92ef1b660ef407b87750dd61bb4a7e8273276e077400a959d033e3e84a30cb1f17c22a341ea83b31f1251843e14de587ba3792b30d0130456415ab2fc3b328c15976b3b8082ac7f5964b19824b052e03a40d092ef077a0fe43ba824b01ee1baca7e8f7d2c6e58fab2cd4892c65594616c8340ac9b144c0cb564b91361d6ab24c2690739591e0e68069253d59160419637006e06cab20c283235958fe6e9810b1d954f069e081c8ac6f00d404156359bbe09046f85633998e0ab46075631872209c2b09c0cd1f75400680090129eb3161c7ac560f80f20d647ed56058c821cfab00c061278142360ae908c82cb16741ee8e4502ca523a89bd601047208b489b56019fb208847eb55d5abaa08bc1168fe4abab45541228fd8ab7b56f4afd554d877a018c04181f12a99573ea7c8d68ab27018c0bd4de584960a5c97780cb0d6a564ca9c41f383e63792ae5c211053156b614e82970c9656a6032821aab3b3cc436086c31e561d449915593a52657baac7c59b1ddd562e1de9423018e0c1c1385589a7da4e0aac0c3e925713cc63518f30aaef031c138556f818209c2297cd830a5e36527b7c5871edd555e0ab834aa63f168c9b64217842e4c7c10a806f0a354006800822520ad55561e5835707d94c0e09593028653058439a8328aaa305bc0e5554d806e0c3aaa5c3a70ead54fe1b08c0eaa67))) (q (ReplayFast.packedGroup 6 0x1aac38c8764a54b036495255d99d461c34aec565580d65952be2c8830e6d3bfe1158efe9df3067c77c578b874a5e2ab26c3b92c9953de1ed94f68c1f00bc307562f875658babe1c397000a1a0c1c28276af83009489e4e1387ba384a73ac58d1ce955c62d19570a95f01a4a574df5ad3637d25efc15717bd519e03494669e9f15c47a757b1874a5ec20f9c61503e557162ca95c50b695efe28697a4af7b0f441e683cb19295dde20481df2eed478e1889499061d42be8f190af0506430abddc3b10ead5ee61d781acaf6f523c94157b58b2a165c59357b386fe0d12bc5c3af2f15504e1d39412924f249c69857b19ed206b2bc0c6172f015ebe26c953eae8b0334ba257ad8b2a165c4ed57ab879e386a9e5c06f27955ea63db8dc9013a0ef413b83911c9d4a467278dc907224a42a0fc0cd283d5e9e42485b6af4b01c499257a3801e001c06457a18ca217eabcfc5970f6a1edc94b88490386040c2db579d8a62318abb9c5311b1528fe2988a3eaea35d447dd810b21315d6611e822323b94306bac90c102163f0a860d7592181402ebb9904b0456402abcdc5610aa6138aae2d5c5108d5e661538c5898630ac415e8c30af2f014443357959d92042c6e8579382460532bc8c21f046a4022bbec1dd2ef95e3e2c68764af1b0f44791578b8766315a7b7c3bf1edd5e2622a8eaaaf0f14c452342db89660b6abc2c07b032d4ee616e93b8ac6b1a9cb594f39ac6a08fc1218f38af074fa40db577185065dc2bc0c04108395dfe1d281acaefb0784139577baa6211d2bbcc1570a355dde32886a0aeeb185430c8310aee708a412191e0aee318dc9cb576f8c2e10729ebc3c127ad5db62b8856f1ab1364629685271b211ffe3ff8806aed715cc2b78a8885fb0ef417e5769878258943b24df98b2a37e2bb3c31f17c920e641c84fcaecb5d94805821f1ff15d9611a822923715d8e2c58470a92302e400e42db85b65242ba8c0ff02063f829dcc71727715d0629385311b01581e74184e1061a137a57bc5710ae615bc57b5257a316454c8cb909b1dfe45c28e3c7b7035946de91b9257088640f2836d1970c5e45fa7dac38906fe0c5a1aacb7106aa2c8a083d7412ea103f61d283a3074e2a8207cc10701fa41b407c8fe081fb03f40808fb4a0cb019c0414107a13241940838fba9fe3165cb0381c09ef300e4a17423986023de2110c221236e08e4112823d1fe146de1108245045e3fc211ccff3046246da110d1c72ec6088411c8ff0aec7475c111901ca38f471c8dd822d1ff55d862988bf6ae875d3cba1575faebe41b40828fe0aebf04240858fb4aebb0e441c18316ae7314b42988d7aaca301a4035965093ef5ce44fb5343a5ae4d0c1ce575b80ce04628abc2850502455abacc0ff020640f2ba1cb2f16760a9c4e949f7ae7a27dcba18ba6ae7b30845dd82b9140d478e142828123c55ce6b9e9738aeaf17ac2ef8720aeab14b45c15753aeaa5d4c58bc2b105862c5abaac9d113a60aac4e6575396760ab458d4a0b817a282aba8cb1b16760a8c597574fae9e2ca415889ceae9f0a9415e89d0ae9b165c1e7974b8b6e4cbc0e1435586aa2d8aba4c52d1aad5d1ea2a81c2ae8b0f64b2d574385460a9c4f15741ae822c5c1528b14ae830aac15b8b28ac13165c1e79608acd70d841ab89e0a7df59ac9f7573f8a4e14b46c75739ae7227c415b89deae7b0af415882c3174528fe2968a3eae7714c403d84a108b13eb60078facae730a9415589dc93ef0ab415189f6a677227494b824b07ca4cea5cac3d1079e2e52b9bce832bc64f8423a54218b0a4da43b047ed87661edc94d8dc9284202743f652e1a5c21d62b67c5792d9e2102124c2d504915cd69f0957303655cce1ce832d052d5cc63118722ae5f161c0dc572d80d205dab95ce7d03fe187c238568580c25a14076568780125a1ab94c009000e03b2b7dd6cd2b25020e01c8082a76716a49d954238786508ab72c3b707c25b92b45d68b1acd396e2c383c30182396ab45d6fb2d155c9e112903ea11f0f6c8474af182662bc2b92c5a927f15b9e1f296e6ae4755e4af193e11cfa5c86ab996b0ae3f04d486f571d87420bca178c12b03ca0bc2b8dc3a70eb11c163268704a75f156c9d7424984920ea43c057198d523d823adc3ad0eb5500e2f59402ae2f002400b8150ae2b46f4b168150ae270f1ca6256ef81965bbab7dd5b32df51b1e97986790d8d5c461dc94c4ade75bcc688570f878a0e72b6dc09d2db55c3600b801101dd5c2e2c1856b08ca139a3f6c68304e9151609983ab03365b4c17885450fd95b4e1d581332da63b3ab84c3c50d625b2c96756ad87ba5ab2a76c2e1068541ee1e894ec9f7341ec084810b1f715afeb5f8d3ea0f741ec08290488beb17bc2fa86c4ae0f4a5c44e933aa5e31c342ba813725e15c1609981a8ae071dd4ad9570186a60bc24eac3c513a92bc609b8af0adff5b849748ea2adfb0d747b48eceadf7331c15a8db0adf3053c09a90d28d8f177c363432782c20c9ab7bc3e32deb0edc1fc448d893a12326a0c3cb07a23502b79c35d1ad15bc60678ee6addf055c39686b525b54bf697e81a8addb190c2fd54f987ce53e23f9c3e31c151fb63f987ecaa6f59c43dc52b787664ada1bec28f2a6d0c9e1eb8735064e391212cc25906f9378630d8de0add7083c14b56e984964b54139803f1d2d) (q (ReplayFast.packedGroup 6 0x2912a2ecedd08fe3b1a9c2d3932a62159c34197af26c2177431f864b1dae3ae473885ff00462cf6118863102161b94a2e4a098506546a150d3351e410a1e799838f072a19043228f77270a3c4a043c0390d6a17741cc855d071e5ffca1780871e2639541508063050e28240e880cf167960b6141847aa7f709f414193fb1bb5609635a86bf266a0a645de551b84520414028951ab04708ac75c581f8ea60e641c786c50d96192c14b58178c961b3ac03ce5f0456392abb3c47f1f51549e11582411e15121624287fc8c9f1d44327833b0e7d516e3a78774a70b0d0c11693849f57010ca934bc98ac6155426f855d083e14547d58f571f222f248d55429845a50a27aac6bb0d7e361a646c28317792f2625f84ed1b1d17767aa8c8d0bba0e641c3855d071e516c74193610c8a18fc3388bc92b420a64a0580f11d8e53fc6f584811b8d53fe21e8ecaa8b732342ee8ec71ba7374c21b8ec2a727159c2aa847303d211c27cccf991bce3d8c2298f669f333e646f584391bd93e6621e84411ef52f262b3855517923a0c2394bc987320e1c5e44f559dae17746468f2da72637ac2218f629d5f60247aa4c8daaf601842ee80150ea61d440ee8f2d301232347b18e551ed618642fd863f1d5d3236abd808b0bba3cb4c048f55191a5572796d57b0bba3a0c0458c8d871e0e640308065052e0e1cad086cb191a3d8c72a8eaf89063dc2646c38f07320a5c3658c8d1cb2399623f8e64991b1b2c24584811f090c861c7839506960c84757848b1c7d0c861908e4b1c9a3e647344321a8b63c2c7968f2509f20c841428c8ca8b7122c79f8fb11f33089c27c8bde9eab3d542188f7e9773159c2aa84728caf114421c8f6a8bbb177432b86bd8072019c044465985062f122eec5dd305619647aa826fb056077431297a11e3e3a0c114826e8cb3177422a84570cb2090c0ee8f4d0c4a4d84bd086491e2e3e149b086293046014442e86cd083e607a32cc5dd08121d4c2b3839b0aba15540ee85fd0cb25e843828f171e9a0e3c1ca94e92a62601c18484d706863cdcbb38f988caf1774c158df11bc63a0c35e86590bfe195c6f986a918291af60ee85dd1bc61894bd08ddb26c219246fb855d081215543a9856707361c146ff982b1be237aca9884bb26c218a4a7482e708a21b646f684d71bf61bec388887d10be08ac32f45dd88121d4c1cc85670ea20e6c2ae838f0aaa0e540ee83ff305a180c22785dd2f421c142fd86290c922ee4025807100da019c2128dcf06960a846e38ddb1bfe37dc192828703ae323464a820d0d7a1cbca2d4bb9b05a113c223957b1bd51f866fb8ddb07320e3c14c822b17711776c16844b089e188c30f85df0c060ffc18c94ff009601c403980671b9e376c6f68df31bf6371c31898171bee19d414385dd304a37fa2eec1d70df60c942ee87e1041960be1428c2ab05b3b5cc15c1dd0c325bb25dcc28317715e863a9875108125e82385c86b0e161a2ac12c751304960a63728deab04f37ac2288decb04b1934285873caaa74d84aa4980708aa554aa12c603089e5092aa4d82508aa5522c12cf630c923e14c11c6db0cbd6086028981f9d164ffc7c28f632a8e3962a2ec66128ba4eb2a1cc797102e50e4969581da8165d7ac0bc75307320e3c3249547052e1b3ac06c6d71d0d09be12b936100a219247cf980d1c5609bc7cd8f7f0dae042c743580da6c219247cf825700a2041474386dd1efd07162d181c4a7374e6c96956ed8ea61d4420496ec9d1b00840118e0690cb2194a144859a6c2189420387530ace0e6c2ae855503ba1c1432488591f621b4c8d54859a6c21924207981d1f523c942ff805110b2115cc0b980d03163a32c0ec6d30db23e02c0dccb10d6e32aac0cc4d70e41605e7b38f511f2a19249b056738bfe59cac0ac387071e1d3c1f98776b027604c6f68f67086e3d42c09d8131bc611047a45813886611346f356058ea25812c08c4db0e41603e76984511d9560363129418b0171434ab25809b01210ec2238f48b0133d8c21a8f4cb00f18047c34ea7859a1f9c3f586cd10c23a9c32f86011e511d162e18744b00b192436758038bbe1cf29b0c7530ea2077420386250bf5199e9b095531f09129e3048667094d5f561dd97d482eb08ac02f8174b00309840f5405780ae08ac1408174afff01940415663846e0984364966305a15ff6301843527b106ce1dc81b2a93b160ca4e84e682eb18c40ba563d806e58f2bfdc1352a6e1a6abfcc6b91e455fde35486f2afeb0ec43438f4eafe7033c24d974cafc304d4854930b2fc15fc62d383e303995fbe0ad936d06a659d2bf6c36d06895b2618496c8afd7018ca2957e98dba3a1a2eac5d50e215f9e3d187dc8fb3017c14193ff0fb20b2a437c0bd08e9204e409886eafcb0c6c3669416a8bf0084114945e81b7009406d53ad80a208a404052d38c7a4eb220bc41725a60832bf1d1392296088c7ed41ef806607babf0c5231c4d5cbe1dc972e9027204c20b57df8406456abeec58309bd5ae600896b8afb35f645fa57db817e09d2becc07b13d54ece1f193b2afaf056c1ea8ff0afab1dc43b0529d8af614cc94e53098af216c498492acadc70274b7157d3a15250740e057d19d9e507470d432785aa0c9abe7c573138d56761dd959caf9b079c89e57cb8c86109abe4c7af0b711a0634c8680af8f) (ReplayFast.packedGroup 6 0x589c2398683013a2476a3494e690fb102c203840d0b06137ca9f84730e121a0c04e900281df24740774333866651ea2e9c7f90ba61a32433c13702662a22430cbcd026a2a0a42cc06528a52156026810108aa02023f0c6cd102e42ac105420580a6009410246618c0a19823a3d13f046a3f8a387c3b92b0d1c161d886870ae21d6236fc3b91cc5196632c9197231610ec8bf46678cce2c8a33bc677220a13c48c3467789de13b488846678cb62e5a32cc659231a10fc8be465988a210e48c04639811a0fcc1dd87748bbb08dc1199164897b08cc90344158c0a08dc786439b8066105213fc57f2fa909be33e8e9e810f3b2c9c98e83008e021c044808b00c202fc08b417587664b2ca734087810e4e4c312817504fe3eac31c839b04de4e4c9b086290bba3db47b58e8103d218fc32280231c3e3dc45048f12873718e49c9862504fe3eaca74830902ea021c9b086291d06095c20385dd0ea61d441cd8f6d1ee63a040f486010046387c08582430dca2cf4aa48f1310c24e9c3f58f71059a595c0bf827d1caa3a9419c95f2873707749c986252f423ae49c993610dca53a431c81dd0c4a5e84121810b0aba101c2aa87530ace0e6c382827f061205d404386290bba014425e80810f36218caa94639a72605d40438e8304ae4d8431285dd03ba37cc6f381e930565e843248dc31be2376c3728df7021208ac9fd939c84ff05d49c993610c4a101c3a98567073615741c78555072a077413f8de71bbe60acbd087050c9237c46ed834305a337fc18f87e084ff05d49c9936104fe1944763427f821605d49c98e8304ae4d8413f826f1ed63ccc789863f047e0144bf48f7084ff042c0ba808727264d8431485dd0caa3ce431c81e904fe387c7998f1300421b94a8d805110ce0a0c7bb86471ee109fe32a810b27264d843148e8304ae189402384070bba1d4c2b3839b0aba0e3c2aa839503ba1c1432483430dca2a1c13f82d11e7e282478542d1880e19647928667273a218414287eb1c960b440c2818b2cd6064474e8e771e361434a33465980a2219c7438fb08c734e4c741825726c23db479d8f210c9221640288e871f5113de23f8f9e82eb4e4c0ba93610c8a3b5c27b810b272605d43a984070ea218949d38087048611fc7d481e9023627b227bc7532726101c3a886251cca05d69c9936102ea13dcc1486dd1be218fc6fb44f782ea1b4404385dd0dca1b7427b8bf917ed13de9c993610c52177431f8f9b1e3e07a4715802127e2546a0bac5dd27264d840ba84f70216014c04386390c7e191c7cd8f1f1f4a07a4114827f01021e5c3668817282e4b4c39a8c1c8c7311f404393931d061774114847f1f521aa45fa44f79be218fc70c417582ea386432a841f27264d8432980870bba014c121847d0c72042c040802109ee07a4bb346398f2e5f94a1c44f788fe38c223ec47f1e4905d632a808727264d842ee864702ea014c121847d1e4207a4085827f2a7911f69c9824300a64d843238087097a1774085847d275912f632a93930c4a1774011827f03d246ac74488671f563cea23ec5dd29e509fe9c986250bba00847468fab150d05d69c993610c8e1ad420080870c5253a41738e8304ae18942ee87471be636fc6ed8dff03d2075c115805f1b86219c0848ddf06123eac6fd8dcb0df61e843008ea710be217413f887d10aa205c387871125a615d425e84f708fa19dc2a64087a7264d8431281dd0d0629049c280871be21b7c31c81751bcd18e66f88399071e5e843248ddb0de237dc14c822b0cb105d69c98e830d060e641c382770bba101c312936114824e140438df10dbe17fc71f8091083e51746ed8e39045605d4323827d1bfe18e46e780bf1f5d517652080872726189420387530ea239969d38e189c7f37c43a987511b8e015c6ed8651274e39946f34087a70a4e4c741868307320e1c13b93610bba5e5c043864b28ba607c3688e3f1caa3dac78985ff00ad38fe04393931d061a0c1cc838704ee51749b086470c964e142ee84811c9639a4c03863928ea38fa043d3931d061a0c1cc838704ee021ca2e8e64b06302fc741545da726011ca2e4087a7263a0c3418399070e09dcbcb80871ee15e5e9c98e83017e4192043c68327263a0c1cc8387010e09daa2ec0612a11021e9c98e83017e41940435385a7263a0c3418399070e09dc5209361305618fc71c80bf011539962408e649c73379c70cc47f1bed2906341938514825172543ce2b1c2a38e4bcb8e1894834e4c9b08a41305619243784a41a7263a0c1cc838704ee4d842ee8a410c7e191405f8a8717f211fc1148f1297f308a47924a8782162792520d3931d060e641c38277013a4d842ee874f0de2191c3618f61017e29041218a87177a2fe45fd8579076606b47c7d48f29ed29062ae85630a2a3e3c7b58fa5021613b4520545da70a01dc34193931d06095c9b0945d04de1b8cc18863f0c821914c199835301b0144085980cb06b11fc789580d84526032c19c55d0ac614547b88fb11f2a3c9411484ed180d51769c2855d0aaa170ca2e5831a72618942ee85670aaa158ca988bf508ee3ce4b648fab28b1517636f93931d0660c41218c0d09365172c18d3930d063a0c1cc838704ed517605f89eaa70b1a0c9c993611d0617742b3855508ee02fc9c2982b0c9260c29c2d38528b960c6378810b0dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x264c46585930b6e211c44e899d002a236c470887d136a245c7778e131295238620393010029236e23788ef0f06264c46585930b6e211c44e899d002a23ec46d8eef1c262382477c407002a1e0c4c9856d0ae215cc750930111f111be203846f002a1e0c4c995df2602126447748cb880e00549808783002a5bdc237877488170f7470d85272c21101e203846f0f06232c4c94407935e0054944899d0f06264c2ca840b080e26a447a85890d6215cc23c85b7013a212435b87b71e460dbc0d6499d88de2672740c5731ba524b61ef892c9cef0d8c9a84e658b2a3bba6e9c3db2ff126261f092ee927702ec138446f802a42ac237492d86c6547a46ec3dd1c3522b68008223047a47aa443c887046608dc10f91d68c6b568c382446fab3a26a2204c3dd1e2900662459098802b25e400a8e771d1900564bc8e810f06102c20380152a7e14f200ac9790f06264c2498683000a00544bc8e810a421e0c4c9959d003218d404e846f2586163c45685712b461022456c521127623e42b983af238e16c231ac01512f23a04290878313265674205840708e615b42c185930b6221243db929b081224ec47c89890bef0ebc34d44098eb2539c1d888dc802b25e420584072ec651741dc858b0f06264c00a81b7289a124c20484071cca1bbc49645f38eea0fe225fc3db0d7e03449be440d810e3bdc77884bf1e0503be31588d4803322b4204840d1f0a3d8c00c848b1cb10066204840d1ec6021c89e874f0be617942aa8407081611c435984730032043c6e99796803310247b188ad1f0a18d42038f4d010e44f43a785f30bca155420584710d661b441c385ed0bee006407795870dde3dfc75788d4881b1d3c2f985e50aaa101c20584710d661e0c4c98493081a5e5e203840b0aaa11c43688387071e0fe43778409080e3b5c7618ec70c5e2352a49c78b0eb11036043855d0aaa22b4204840b081a3c0423f9492af23021c130913cac4f0e64b13576789064612affd791227922b64568783132557e62ba84ab026e57629c2c76d07f9403611a821f046e40329b0c08704e14cae37683f8a5c30394a7c497db0220c3a496d22d248610dc82443f5876a0fd2473c3d71e4523669c2962e915b22b499586d10812102c20388d92bf2162cbb184730dd648b492192612bfe18bc46a81e9227923669958ea7115a1ad42058407136a165447a85731e4616dc1b788490f6e06b40d5809d08e6160c9b048d58c0600cc11b94d8916f08dc89e48ada656102c2038ea7115a5d8c4d448b181ca3a92456c8ad12fa4cac35486831d4e1ad4473945d11b2235445888a1253615c43ac83b1093622da458c6b52bde22c2473c8fb11f2237446d85710762230e97095ee915b25f4456945d0926239a456d32b1d4e1a0c354897d115a1bacb8888c311aa15c4496875891874cac4be88ad0dd65c44448889d1186236624d88d891871ad42ca876b07a2230a496c3a7076224b24bed32b1d4e21f44be566f87060ce414b497d892625f24d1c09d022d23be477887d1345595e73f84db237958feb378004a38f471c4245627810e09caaffc409080e48b4921843524c14a661d78263035926d64da887d11f5488e0438399070e09ca90dd7ab2532590a74fc15d22253a367468409080e45bc74f917ca2f7057488348cb8932232a74ec4071d3a45ea4a5c8e110fa252a732c409080e399491184350886408a732c409080e486c7329238abf3102c20386e92ec51eb634d81350f59554e0f38d2eaa934d9c1f654f3a6161a6a25ec237097951ee09b97ee91ab126c46a48ad893622b2461c49b118551a61e383fc9d4f1624753546780fe0662855c40b080e1aa4855545d8816101c2c580bd08e550e605e8f6e9e5f1a9c79753fb8b1602f40dd53f1878e06ea1fac36307e94e761da939ca75b162cafc53a7a2be3f6c2219164a37f10dc7f24fffa37e08a47ff53018816101c35880bf26014b2696481aaa73b0b641b18312a7270e9caaa539185b20d8c1ef83409d3b10248c48e9d086a46a29c2d30b0b714d8643e813513114b2e1ed95c4a3c3055c396851aa26f44dcbf148cb8936232a855c58b018e11e23d7c7af0b613a9e20584072bfd26a675389a8a007169428a4fb1846e087c8f0470387c61c0a7d7c6d10cd13e961f093909e7f182cc004f3b84c21b2278dd46f098d3b068b8917f086e3f8a753c87d11e93a961f4929e9c731adc8c84dcb890211fcacd47838f0625e26dfc57d27751e0e20484071b7e3a946e587831d8a10c471c4ea588123b1c21a8e9d1dad372e6e5840b081a3a042de85bf0ad53a062048e9d0cb1372e6df840923123a042198e39234136fe6e58409080e3b0c8bd916d1d8210e46df91709d3f10d48c64e9d8bda17943374e8d8812101c746916d087645ca746c431088e4602740c409080e45ec21891889cef17b42f286689ccb113cb1f4a87950e42a271fc1d903b61e0271ccec91d9636fc8ca4dff819e54e26e7c3e90399372e203916e9b7f16fc2de92c293071ee441684c690fb260c43e4a09876a0fe243ec849141221f4290857913262fe62c985b490fb282443e4bcd87a20fb243ec87d132528262be8a089307101c4c1487d880e164c43e884913071edc94d8dc92dc6539a43ec5790b6a21f429689829163126c4584a87a5d2539a520c7090256503a504c40b080e) (ReplayFast.packedGroup 6 0x10f4102447b80a608743a9874f0c3a1acc375847b1efe13dc7b5447b88f617fe7968237175111ee04385fe80a7087404387530e9e014c30e846d0d661b44375847b0bff44f477a847f1e0111ee12f8e2b1c46370c70f810b1bf9014e04388510542042c0298efd1f363db43728dfc80a70054150810b0d8e010404382611df63bd422a82430bfe3c343178053278e217423f80231f5212047398e47012211ec77489210fc24a8c74c447b8ea6192c14986ce80af03bc2378ee5010e11ec32782a100ae3bec1308f9a8543021c6eb82611be5015e772846f01de11ec3278851010e115402b8efd0c0a009459e82a080af214422a82430dca021c2ff8261266a3ba45fa80570de2551c7234851af223e02327c47b083e021c58e89f9227a3e046f582370c0a0094370864f10a127e658e8087043a11ec4fc8dd7046e1b945dc95470de22ec25dccb1d010e087423d89f91bae08dc99a8dc707320e3c14b8ef31bb527e637284550216317c4fc86f12a8e046258ec47b010e1d4c77d8f7f1f3637c4371860b021608d401281eb0fa221b43f582cd04fa50f4c028f9e8f43159c2aa84768d8f021c3638b1d1df91b1e130825f1c59193e3e693450d9a217cc10864f0c5a197a23dc21d010e1d4c3a8874f0c3a11b435986d10dd65ddc23d86c7227a37ac7118f851e2e041414189a88d8f0e641c782990f4208ac36347a1810e376c7748f252f123852363c0870c621b1c3d08dd71e02384422a88d585060084a8d47a18c0a097c6538dc28d8f2ea45d18455050637da23dc0871df63dfc6f88e2b1f3e3c7c806810b04be594a10ec08707320e1c138846d2c4d03be2378ed7191a3b9404380ef227a3d3411b821d1f0a18ac36d88d5010e44f411b821d1f0a1b6c3158f4d3012113c6f5806708f61d0cab08e2288f7021c89e86112c7108767a68087227a1d4c3a786eb177237ac227821d04ae1b1cb4f827d1f0e3aa4406930f0d9a217c23d87a0843b113c043821d22791e863d0864e97732fec5dc40ef991a3b942b385551d8603bc5de86eb08e62fee5fd981f006a54225fdc061303d2ef676e8de30c56111c37288d481df3b946468ec3088e1b943a98bbd17f603bca408df681df021c0778dd697f732347618bfb1bc7021c75a4bfb82163b945de86e51bfa4cd47634bbd888e1b940438399071e2ef47748ddb046e042c5fa8bfb1bfa1bac78998251e492ef622386030dca021c1cc838f04562fd43758299177a0a0c7808df700662cf2653c455004a2cf2646c5550ace11c2327cf8b0c9e3c5a62dc4bb0e49222e370860900660984b1d446f802a3b943a985670ea2155423781df0c8a17ec4458e18963b098c708447d963a2fec3b38bbc88df3b9423e86430ace1554a16888b08e110361cc838f0532021c1c382731bc611bc2068c5b1ef611246f64c5b889a11146f5440d98b6103413091e1191a3c82206c5630aaa137c0438ee9081a0a0c6534c5b8ac6155426f8ba918b64784206446f810e0e641c382731e0211bc6fb8f951f0a3ea42298ba89c33185c2384de3810e3d347878f571bc63bc47ad8261301911f6772808707320e1c1c78f3b1d8e471c33886d10dda1bbc14c82731c32022c07b92c325c611f48eb9329260211fc78b53299f0a3ea42188ba8a603017c1418e87177a09842188f80a5c7021c1c3838f072a51449fa9475062e0d2c1b4447d843e11f2961c0871e0211fc89e4e19810e38648f08ee90452375a8f0c21f046a376a70cc08707320e1c139838f05323864a7f8bfb177a2ea435f8fa89c3338646f551c79dca3cec8558ec6a2ab455465e86b71985455635f86bb1b513d567aa981aa157158c2ae8515010e0e641c3838f0ce21bb4377829904e642ac23ec47d1e2d42ae85591551f520a0c5de842117813ea60438f0104c23ea28aac087043e0a8c77b913d1e0e13b421c8ca8a157021c7b8821f1dee3c0478384ed0506309a7b8cba908422eb27b1cf13010e3bd41cc8387071e19c437686ef043e0a647b882731eda0a0c1308ba29e773b1c78284eb2c0a0c6c3208f6322aa471ca0b87db268a222c338942b0dda42ac8eb84311e763e028ebcf4d08fe3d6a8e3cf170862579c7875155a85642ac10f8f1708623c3a855c087227a10c47784f63810e3ad475c821f27353c163a886410e793abe07d89a892fb021c3a883870e9e0e5430a897d2da13a9e09192c706fe06da74ec49b25093a361e783a50ae65e7c0d64e1386ba486a4dac01507ca092c16c92bb28220694be196c5003a5944b7549af87220e0c18749a9846e097c782499d8e9e1dda4c9c015015a52424bcc015016a4b8a433cbd506ba2fba430c86710c1252e00a861f2cf9063600a818d014d104601384110101245e00593ea8dff1bfca764835906a3f941149154906b090c1158fd88ecf53dc949936a8b630d34b7344fb85b2521a242c59b0e9612ac2b785b1108e227441a87690ece13ec1bb848491f72004b214019a32200648be48f98d625aca47ac77d13a923be2b98e3726ce21f2470d4bb1091236e07283e926511e0e1d0878291974a5c44e928123c2575a3c1c35d07d919a624195c48bdb0fa4abe45e58b5222c200ac9790bda179400a86691d1900564bc8e9d0f06005243ec3a5179911be11a8df6802b00547538778880f16b43be4015880e577c23788ef0f06)) (q (ReplayFast.packedGroup 6 0x1e9202bc057050e000c10c827b2a4e021c1c3838f072a0d0c75c82d100c2514c1878e711d6a3af41748ee085a318c4a9380871e5a551c16884551e6a44f47c28f8b0c0a1b6c43242d1872a0e3c1a182d11bbd015e143827b00a6086432a800307321d441c7829700ae0c7418f8e4b050a3c94a3c850b0bfd0c7e3a8828108f651e4285864e863b000c10c827b2a4e2f1a02bc399071e0a5ca93831d00ae3ae45e382811ca2111c72c431d872a0e3c1a18399052e021ca93838706222f1c5ea8be5063a3c2c77482eb1e510c760438395070e0c441408e4d010e0c7c7838fb31cd20bac1408bb6854315c42ca9492850f000c10c832104f709ec18e806504f60a840018219071e0e5414383510caa0d2401a86568737588c29c427b84f608621a8c753302d0a8610c933505423cb4150831d843219540018f3917ed0a867728003043260543689335011609f404380f71d8e3ad476589a9090238340878e4284f74cd4137cec708763b2a103c5752bb1014e1378003010e1d441c3874f072a081c18e8d8b04f6014c10c8003010e1d441c3855d071e0e542b1831119f21b5499a88730a2a36041a8834505410d4632a97eb1e710a86698873506a23d12143d4d1068a085213dc31d17ed09be18e80530432000c1378f51266a021c77b8f37047618143a8874f1ece3c449ec82e7050e217c987934507361b2425d87290c3609847c8426f863a014c10c80030e8a378c76182a11e6608dc317860506564f6413d8ddf10be217473d87a3102e09ba150c6050ea215742b1823b2ab20a84310832b1ee6130401986050ea21d3c987934507361b240f684bb05ce1ca430d847c8c4318143a78de71bf63c449ec82e710be4c3c62d839a85430a8476344c190be59e44398f76854308ec26095590c0a1d442aa874f0ac618bc78893d905ce217c42e930f102e0e6c33e84bb0fb23a3c15087290c3618823ecce950f47047c01b891e8e8b4cd402946219d123a44316888a863b603c10c405384320c74029821900060c86a938bf6863b0864c07838f00060864a93839506425fac1a08bdd1d2a3ae418e8ebc8643000c0438387072a0c3c5e583210da910361a796de86431d442aa874f0ac61c8c392862109c10a8639293d109c10a1e79b82eb1f2d086676b80031dca021c1cc85670ea20e1c2aa874f06421d14b688287302a1bbc139840d04320a8436a945108e10a860438399070e09cc5e58ba510a2112421e82a104c23bc4a168ef485433d5ca168f6c843310340438ddf1bae0a8410c8dfa881b021c2068ddf0466375a206c087046a08fc77642879dca000c3a787510e8a5b4414386170c2619c437687a3266a10323d1c08707320e1c13987510aba158cc09840d10e61e8c7998f671dea3d24aaf8f728f47021c5e487a31dda375c0c88ef68f4709846304287802a1d4c3a882868e8b005404387530ea20e1c1ca83112eea25f4143c7452dda17ec32286411f3242ac1438de68e8b17bc33743219dae000c7728087070e0e3c1ca83f306420c444be874486433b940018ed7071e0e1c1f985670aaa0c844ce86ef0f4351d423843219dca000c1c7838707e61d141c7874f0ea23b94b688003070e0fcc3bc87a30f42185c01d841d28824a744ce86ed10f23c141cc838f053202247b1806106411e867728003071e0e1c1f987a113391f461ab96ac8f470e3c1c383f3133a51443d0c6ef19191d162ae85550e891b5604386d51dda3c0c1768e728dab3d0c17582ef1cf50876309821c88df1914ad4421d8dde1aca103d4990c420c3c39140efabde1b54a7340db87d64e5a052c05101b5015e3a8874f0c426062029d82708aa115c7bd400388de3b943a9874f01de0874029803b00ae1a0c30e846d2b921acc36886eb0f42543c04383990ace0e1c2ae838f0aaa0e542b18299000638ac7088e151c4638c414184511c424fd426c83171c6a381c1778c8a80070e641c78299010e1f6475a82050056097c0528f7f1e3e04241418e87059a000cb3287e8814b0d343a78eb90e861f443f587a30f9a1b34315825f00560a0c9ff8c2f040e0b2c00183cb02ea02923ecc0871f3e3c0479282370c0a37323d0c46f01de015c2368ee50ea608743a7861d0d661bac32b46c78af25ec232bcde31dba3b5c7558e0c80af03bc029803b00ae022223ec2611ed9015e02b846f00a6378c1cc855d071e0194031806103a20a5c23e8205846e087c78f40579dca11bc07780531bc608741cc855d071e195c032806700c601842ff81d1052e015c10282810cc2214413084811ed919864f880cf165108163278e5e80af378c03380650bfe087c1cc838f00c20a5c2ae8063043a158c02b82050a2e2e8c7b882811ca9015e6f1821f073201941c78061052e019c031803b043a021c3a98387072a503402b86cf0bbe191c20e834b09b20c5c1b4465781de52d4029464f9cb210ec72a405787320e3c3a786f105321ddc1f5864f00ae043c3d0464f9efe3e6c7b58f9f04c21b8c3ec45ff9e3e3c4c21d8f16840b214413086571f21015e3788057040a11ec6158fa904c2120c730447b8ace15742aa85630502593a102c8511f0a60bc72c40578dca1b847c0405381de08742378ee5010e015c029847b040a44f477d8dd708aa090c5d442058bfe081227bc62f0cc108167bf8f9b1be23dac085860b046a) (q (ReplayFast.packedGroup 6 0x74e0998dfa8027003400d801303a614cc0a6830311c614cc72c85e70bf21c8486d430391e20c0c00981d30a6622ac1a685e7001a10741828579120a05d4b7197b0920b0f3c1e5890f2c46257a182c01303a614cc455834d11e23a1c72643038026074c29988ab069a0c0c47841d38026074c18293e71157179c006801b0bf207740a693e48ed70f9cb194305934a004c47885e7001a006c2fc872302964a7472c876a83a70d3400988f10bce003400d85f903a622aa181ca411c9a26120e9c93111e2004c1a683a512320fb440187b703a626c44c58e55132e42a20e9c8f1002626341d2834d07da2004498872d0b4a24142578e671226074c18183052539241647883a507da200494b8e4d0bce077c006801b0bf2078c0ee814d0e42241418b96b506fe555c4b5493191e2004c1a689312c46179473d97bd1c9a25fa498c8f1002626ac1a683d110fa393440187b7134a23341a681d31e960ef41818305253a24c24c6c8f1002626347258e8787a226aa725c34d074a0fb472a88030e121edc854812b253a0e941f688030f6e200444e898b0b3e575a4c6c01311e22634520c3d11361265e3848996931b0d3472693e7130922ae391814b253a22ac4718985136215dc5d449638b4a574a2f7c3bd0bdd22ae725876b91c6503a2f7c1e303ba0c44520830e83a70f441d281e303ba15e472a93031751004e47883a50bde074c2fc873d12c626ac1e888ab134a26342cd80131c9a2ca443e81751caa2004303889d0ed6575c33a87330e5e3dd2009c1df069a004c1a3496391e226ac4b1887d10022274743496386ae258a743c98d1c8a258a73dc57b0a664eea73ac801252e22747154e738f6e58ba738ce1920e239a6131826120d1398e710837525e139862cb936c9cbf15c4aa54e55ab1a0fb2726c3a51ed24b924c5d2e5131538aea9c96a32bdd265e095929c92d7590c4008803252e1edc972895f0b424db24a8c1df03c20fa472a494f8b2a1daa46fd62f11bd23b64a888ed132a2ca44cb492b813e06a2474c52d0ea509663c8825891c7238c474894e8b67164c2d948bf8b1a4fc2459c8bf1c5622cc15f88c8917f22fc4b582c11255081610283e1128a24dc1518922933315c4bdd49338b2e507a142c285050642ca47bc4cf2861081610285ef0bce19ac47b8923126e0e1c0ef81e1054625149958298840b23dc49181df03ba608c1028efa91ef23dc0f081e307760e74ace8557000a1a0c3b285ef255623dc0f081e307760e74ace89992c7e24ca4ccce63000923de7268e5f126e39a41da83b907e2398434188f70d0e266437b85ef0bce19ba734c9371c9a07840f1839d1cc707741308eb29cc3003400d814a9cbf24dc73083f292b317bc2f3866a91ef07744ac8e5f11ed398672683b5077223c44aa800d0036052c0ee8e5f826609848684e59934a392e72589549c6b38d47ff4e5581ca0a5a726c0051c9a4b5a728d1b90456473a726c3b5124625542f785e703ba077c9c4866b03c224dc0f391430dd20a8c14c89449c971c344bf4e47a1ce43e417590e29c871ac41e2977c9c6b08d410f90109c630edc354977c91d304cc474401383be004c00d81e302ee599c0bd405780ae3b02716c57d2b5538ae15e82c9126524661e783d11231388e1e88e219d464ac43c148e3826a04dc4714e1f87565bf270cc26304be450a70ad139043e452a708c64328c529162498499148938362b985711615143e14e850f052d381e358877494870fbc5214dfd853a5a6c3104dfbaa6e42a26fbc3e32be937d6a2a81c09be30b649e64ded8d623d826f5c7490aea1fea6f3c5a70e89378e1d288a1114e1edc3e481ad01f654e2340c2530d01377e25085b89bb705742938ff09b9b0fa407281c89b8f0fa44f84dc3810a3f6a653cdff191b4cbc74e4c5b8a4e16d2617c3b90b02559c5e481b697f716443a94bf5813a04325eec5271c4d2f26bf8885110852ef61e3858d028a58323c5c5950ade1e2c75147c5abf61f1470d4bb98a4612ac2d98bb7a8de13224a5c24b052e4b544a5827097635b5c4004ba9874a4b2443e47b183321ec41f64ba3a52e4a02594c3d1163b0e844fcc5792df927c62d3888f002a07324ced675038125f63db929b21524afc3ab4921a52e4daa445d2a526d51f3e1e88df88f8b20b43e2420b804a088c02887cf041509b6134826d073921ce11493fe90cb009c22480512cd12146048803d00291f8694f837f03710b3e38e96812d65013602682ce8fb301b421446798cf2192417447a5a32642840808fec8f4711d473e913c8ea715bc2da47458afa171a00ac01525451b7e00a86de8e5300549d946d5802a5e0a364c0152ed11a8600a947e8d2f00549a14693802a508233ec01527d1195e00a96908c9f005497d4621802a4dda2ffc015264517ee00a92ae8bab00549bc4563802a398a288c0151be9143e00a967c8983005434b447d802a39d223dc0151e5510be00a962a872b00543494351802a1a821a0c0152c490c8600a932c81570054055431f802a4ed218ec01526d10ba600a85fa803b005400e42d1885214442878468850f0a1c8618481248d0a1e23f8483217909ee3ba968a84df18042ea946a843318b4a04405780ae3f7c2198fdc80af1134220916c80a713649a74003872a0e3c001805304f6015c168828704de0862168c42f0682) (ReplayFast.packedGroup 6 0x11b48d586e12c723cfa052c0cb0f9a469c86e82d100463fb405280cb06010b46065864b1fda0b44180c8652ffd0b463258fed01961f348d380a5a2b20a0474586cd10ba1fe43e691a722b208ac31280471dbe3b8428e842b00ce19248d6829b0db60c04052862b05a246aa180c067069207ec0fe9065178a0b6c18f83012b41192e3e691a721ba090c0c5817f22d2444432591591d161f7c3cd88552325192e19c930d00de086c8c3864b1353122c8d647f9a30e12048c947cda1ba1fe48c394571fda4d0403887cc8ff3464c3fc848121412196c1881168ff343743fc806900c244440bf8fec8ff34d048c388650ff2464a432c63f28551fe623f91ac8f2f51048ac405f80be461c3cb8fed28ae469c8c986e510ca4284aa391ad05061fe407b810f135241ca3fcc7f922f21e5c7f6805f230e00ec5f148658f2e3fb402f91870ff245e4a2b91a723261b9410f82811d163abc08187dd20e61fac23682cd04c246aa3fcd19310ca42843cb8fed043e1fe470190731357043c04547f980be461c3cb8fed00ce111c3fc48658f2e3fb402f918700ce464c77f87f9a682469a0f5c25f01f6023c0f547978f2e45e4308821f2326042c432479780a2017c8c3821f0f2e469c3fc93ff1d1646b4aa390a08ff300943ed93450f331d0c79f907308da46aa3cbc02500a2087c3fc89ab21420a0402687990f2e4d143668f3f041246ac2e6846d2a0e41ca4d5c05f230e551c8c98bdf23591fe63fc919f08a6464a3fcc05f230e185c32194192f7e43743e6c17f2221183e224919280bf017c3078fed087a464a307c05f0c1e45e421891928c1f017c59e863d043e00ec8c98439233e4fd4a2891b121ba183c3e686cd0ff24284332c0610111029688891690302437202fc05f13563fb202fd193004a2cf431e805f043e11fc08591ad014a18fc3cc8797268a1b3479f82090cca46aa59ed1a70c0a37046eb8fed004a2cf48c94dd79b8226ae4d591929b83469c21d919298bf1b34a198e8b214126ae31e821f0902428462f91a70c0a3c344d5885d286641ca62fc21f090242840308c5f20e650cc087880d1d52537c8bc4c5f843e11fc8d6863d00be079404e825f1b82375c3e686cd041209f449f827518be1bb48da4dd7805618fc79f952b235646c437492aa9b8318f44d591a70c7e087c70191790c2e3eba4d5c6e513552f8e033808497bf042c05293a510e52efe085966897570f1cbc74a898c2a184c3af4a41861254124fcc00b000e05ea4d8c0392a1d26ae11b8ddc8157068c05597c2934b58bc9858bdc933f09d44cad4e908e912f625e913c931b0e944008803252e1edc94081830355262e352886e84db021c13642cf8b0a0b3a4c2c3a11c2525660d0958092ab0144a2f432786a60c9a4a8c0652c6d18ae31596729293021ca754945810e5452439c05110e5250e01b938292830f7c73b493b8b125f1a0f7c61103dd17561c585d4926f021c7744931810e375a48cd64726e923c62c18e4091db0f94b9947958b3e1e52100c20117bd1b561df86d483e7184c0f94239810e08e22eac3990ba9237e24988d78a6216e2449c893151d234624985b8919b17bc2b98a910bce0f1c50589ec91570f7c70545ef919a179c2b9856f115617bc2f391bd1d360f1c2d6836d10ce45ac3be96592ec24d648b148ab95122fa445582c9180123362f3959d182a23264048c1c91731b6c5f148ab878e5674b2c8be9180a0af45d594232a82238c3b38bbe8beb5b9c40045ef8ae62a422f3c57118350c0e1259718850b55242da41e39242211a0f0c3c50d62567a009c0bf2a25003649b800d076e5df400986a71261077614290c9050247b2009c3b703c2077413880c7134a07840ee83b704e20274bbe8683123a23c2006c00d126e0774009827512da251415880bf1199004e006893712da004c1bf893103c20774138809d0d061a9c0f18945056223320f1c1e103ba24ec478891d1349004e341800503c2078c0ef86a900260c0c4a188ab11710c0e15882b31191077e3a7970e802707740f0893b12b223c41cf83bd12aa004c1e682b313f2267a009c1dd03c224ec00988f112922504a7388990f22237a00dc34d1ec90036006896d126e077c4c48e310be9003649b81e103ba2464006834d06060fac0f081dd0bce234494685ef003523461ae89548bcf07742f3400d86060fac0ee800d0bcf0f1479785e680371aa4468400d92a20c0c0f081dd11ae23442bc800d0d06539c44c87911b92027413883bd1d9e2552006c1e1034e0fac009800d0036077413a928d013a052c4aa8dc90f7e226c95687090efe4f8a46bc1a700260e940f081dd0d5209d4946809d11da15ccbd881ad07a21edc46b897f90923a724a8c1e103ba24664bf88f09227504c401430383c2077449d88f103ba078449d83a5130a244cb2188011006201c94b87b70fda20c472183030ae6165c9409283030616d2489ce43074a07744a889130fda200c48c83ec930b0d8449148d191a20b244cf497f878655da49dc3c3127525ae73a964292bf395ca9c495983c2077405f827083d700ac6e081ea926324c449148b3a2ae22ca49ec21f046e47aa498c1dd03be25649c4490f8b4a1d12482c34f05aa5c72471c3c51e5d22ce8488283213d22ae16482b5127917e626784b88bcf390c459430587ca0d2a181c0131329)))) (q (q (ReplayFast.packedGroup 6 0x219630688f2891b167c20084030d6e1232431c5a70b02171a42ec4010806168499c81c290b70d844924855874e590a2a6d56d0a9921462ce8817902220f43e588dc902b2304afe88e490231014200815d09f920362d495b08ff701e41af8198899b0ed49d544cb89961504266420b864a082a3fccfb11ca11f5e20a81d08fa70fbc52d47cdad661c7499047a585b2550c18b479d84960e0416f827325aa00fc00e435b86b6219a3cdd297113a257a25fc6930a8612fa3ccc403080a1fea2a4c52d1d46081c44c8549106223a23cbc3c301764b523a1c35306ae33b2394c5cd2972026a36fcd111b2a1c346d946d58b4e10b40e6429f80660a7a364c0bd078e1a9479396588d43067c753856a8d270f6c24d86bf1e4519f635492fe8cf71dfc8ca467993f20d2233bc4f109da446a331ca4319e91976072829a8a7f21d443b889d253614fa32bc4a52c29193e88d912309da447a325c5512b8d02ae30d867b05a1003600680aa8c630034428462f801a19e2315c00d1b8d188600689f08c1f00345e4460d801a30ba301c00d1369173600689788ac700344c94015801a005228ec00d0dbd1466006872889ef0034b7644c1801a1b5223ec00d0d9111ee0068692885f003433e442d801a195a215c00d0c9d10560068620882700342b14395801a13021a8c00d08f90d06006847a865700342174321801a0e5218ec00d06a10c06006834085d7003419042e9801a0c72168c00d05d10076006801c853f246c30894ee80b7016ca0d426f8c6e2352118c54f039908164088229046a4292006c2051246003415b896c840b08c41024245874a0fb440187b72e0908c612b800c844b169c9ee4223853e08948f4822320a5089611e8225201d08be1df8a0a845b24f48a44209915a40048e0823123a908062ca80a483d7099489e418b8ae23a72052c4a52fe902062b895a31d45017e25785330a31013e1f481de809b3a0c02184e4805f07c43504025a3ca1d748f34001805e469c01291790002111c8c94001805e469c0008fed0486017c431879b10ba1b340279187004a45e40008fed004e00bc8d3804d2142551c18c91ad0ca260b48ac404f804a45e40008fed005e469c19597fd233e217c98794250976013a02fc02522f200bc8d3860327b2198c8c3802f234e18c4052404f8c5e217440b865d09d614e2000cbf7005e469c0008237228d000600081ea80630b7cafb4001805e469c1158001230e464c01791a70c6200948bc86031e1a1b9442e8f0918be41ca000c03100024282018c02522f200bc8d38eff2325000601791a70c6200948bc86032a8e46b442d86db00025362017c02f22b214740188fed0c3200e4a2b9187011219bc030863f13524282018c02f22b200948bc8031086e461c02f91470c32545a018c02f22b200c402791470c3221cca5591ac806300bc8ac851d0fbe1e6c3ed930f005e45640409169004a45e4a9490dd006246c4b64895520e502060129179004e013c8a3820101021f6c9878191233e062c0c290dd2222047c3eb91b10c1a104a100c0250c1e45e2040c02f22b208b4028802522f2009c100880d102a205c3ce81910102467c0c280f7045e4444216918725a613aca574201805e45641168051004a45e401382450b9a1824104820123550916012841322f108be07f90a0840309f40179159127e5902027c245005f013c7f6802f21ba062c0bf9169282a4442027c04f2746019444291ad232611fc9a09186809f0194ab0402f805e21647f6402fa32600948bc802f2a52451c3088033282a44440278449046a2efa017c02522f245a442c8fed005e464c3d28449047e04644f2402fa32622148d6847f0601009601291a70f2e09bc0178025234e51448cf822f1fda5fac33b851b2222017c8a3952922d2089c100426f845e3fb4a2b8025234d08be0178025234e51448cf826f228e54a4117426f805e00948d39451233e13dc02f9159005e00948d39451233e5054117c19122d100960178045293246c4300822f05a210ac3258fed0e86451c0129523268a217c13795c9235618ac8d6841527b2461c039948484df1d0c8a382d1005e52648d8822f0c963fb40129523268a217c3e9887f05d612ec26c826f08ae467a3a1c64b1fda00bc168953109b206448cf464b885600bc022950e88574564017842b09b254c428ec05f228d10ae8cf842b08a2464a168c02f22d20b4411d914689ef061c88842d185a23fb402f91590856110c180442b845e2fda168c02f10b2091602f9158845f00bc11791690476451c11e82251fda21648ac423b8c4a3eaa117c245047608bc7f6914703d726c48ac40a5a66a4562017c1eb005e451c05290a100c2011c04441eb8f9a469c86e8fed004607ac168841588aa464a168cfed22b201448d3824323261b94085953c83d70294850842b21ba464c23f817f230e44440c5930d22d100be05290a10f9a469c86e802f03d60b448d5841510be4d143a1846d20e510568d384f7230e10548c944f780be13dc8ac42d19fda017c8ac91a7046e00bc3708f3f268a217c168918709ef194418c442b910a46b2168c44309ed07ae8d381eb268a217c02f9159046e18148c98f0d230e194421541eb846e1e62052c0a5228e1f348d390dd005e017c8ac81eb20e60b44180d335230d07ae11b860503d50b4631782370c0a) (q (ReplayFast.packedGroup 6 0x15c42da884d103a0dc441b891086e304ac41e83ff08023afc76684d9118e5cec4b942318f9625bc2b8840507fe16542da88491056131438488530f26100c3a594d506e20a841bb8df92b8a20f409585db0bae08c49c9834d0e6e220c43585d1275a1d8a2e8c6d70ba2176415e868c8ec7216c3b188bc8f9721943e5896890cb161c3a58571103e263c2ca83ff080216d4426881d0f9624042d489672e76230405e848d0fc11f2e2b8840508061d2c2ca94d506e216d4424929b0eae214c3c983771bf2176c2eb85d10f964e4c43d8710898f06fc4c789ad11e6131c4d388331222577cace899b1012233a428c49910735f24ae844c7934e26b43de88f3078e21444b784c71416124c24d88c4898f0ffc20084c7107216e44268853103a1e4c42e95fd11765cec4a6485d87a21e0a42dc3d10f0622ea263c5b902562124415898107fe10142b784c690a346f4479483d87fe10142b78f1b0ea5167626d859c907312bc2c3871d2d66051cb3f8f6e906f16a41ff84010e060f8c0d98091039a146402091710a1a45b2419c5a90e060f8c97a91bd105f18c40e640a981520caa40fc405080606742cb94d4902b12dc0b4813d29451e6607080dd003914d61f4841503910de61b983e70b0e072494f81670ab61734394882c86e70384b0d41bf837e23ca118c405080616d41bc884706e60dc43fe41bf837e05743de8591103e13ac118896f0a6a2604488816102ae269c4b28799294914d61ff840508061d242b883a729aa0de429a8ebf1d9a060426c8e6c8f330f1c8de841300da1e623e5c3a106ba0de23d9c6b1259e1374a7d451d8e124b3a1bcc40508060a141bb837929a908c61dc815d02ae08c40db8587102e241a118c15702ba08c4aef851c84630ee40a2803d120e06e41f182308a3b04ac0ab815d07d605842c8851d294e241c4578e9b11fe1ecc2da85b90ae21f2c48a47b39096144c3fd88fc8a3b100420180cb0f661474463849b102a16e23d9c157002201b4035879902a24e444b0479987fe10048b684d922fd167626e9170837f1ef447981bf080210142c884fd0f1a212c2da85b90ae216743d989712bbe1e623d9c401080a164427e878d109616e43e585910802101427e878d109616e441e87b312de46f40958195069a59343b7849913351f2e48095df2b3a22bc252890a8f33126c469459d903e26043de85910802101427e878d109616d42b888f3107a1e4c2ce89b307a21e0c74d895a8b3b1ef42c88401080a13f43c6884b0b7223cc41e87b3078e216c0ca81970256042c9fd88ce88b315c42da41bf880210142c884fd107a1ecc3e5819d0b3a07041bc87990ada15c447981c1079206fc0678459295204ac0ca834d2a8920b61759448891b0384246481f903e1ef2414c42d1169207e4d6881f0ade166c3a584050806535240fc4bb09d614d610385351d99205e1f182312951205640f848e8f7b081c4c84459902a25c2103c9ad08b2263c103882d0f7a20a44bb8529102e2442416c7bd10ca081a414c4590b36168c475860d12111ef6103819b0e9611644bb898f0f7a166c42889112fe237dc0ab89a70af21e622a6c77113a911662d2874512c614cc4c0845912c614cc1038771106e066c2908405080622142a689b310521d2c2cf87fc88b323cc10384592bbe233a22cc9630a6611644c044cb8b4a381222cc9630a42132c45684cb040e258c290854d105e20cc40e87bf134e25dc3b8959d08b227542fb88388a9b15dc4b1852110ed132e479857d040e16942a684cb0b8e1dc43b9897b09462682265c54d040e15f4a54812b12c614841ff882d09961c2413f89a6905b081c4b18521105e2074487877108b225ea2a6c2070afa52a409592890c1a258c29083ff080a15d4263882f105a207444b885d08b215d4481819d0a9921762ba82070b4a171c3b9883907621d64343899a907324d4251892e8a9b1014200840310ba033c2d083790a991ffeaf784832a71081e103896e8f3310142008798891b037417593ac85db4a6c3db90a9132e4ab202fc5a500bd081e4d682ed0afa25dc20287ff0a4220e405e93ad2bfa282c09589a706fe0efc4ab8207130214cc0a284d9091a11cc48884610c4120e63ff852112ee0bb42028401123614cc4c7848d11aa166c48889650b4e55fc1f38947039a53dc0ab88388fff15f49dd891112ee170c2d2848d931e1ef42ce42ed924a169c246857d05da4f6c4d342ed8ffe263c46789ad05da23cc94482bd12711ffe49281bd091a248c29085331236260443196230eda25944d383cb0aea1ffa491c977119e36fc491492592ee233c491c49712462442246c99b091a233a491c3cf10b91ef6294898e81830f0c3de80af036e0304315485d819e217222cc3ff080201ec22c48e588ce1a8246ac31b11a920463a080008fff0ffc202891111ca23cc710858112ae3cf4b11812b12ca131c3ff93928ec70efcae6459d8b3a20443b197aa92372394479448d935a0f4424648e593020ffc2028577026a260c97248d58e821cd400048218f6e4e02246d5bb10421232176c57907a20af40cd83a70e921014201859b0ffa1ed44008891215237241f682b10eae5c6c04e82ed128e1a0c49c94fd12ad20de2bc8577130d1e663cc883709f922b62bc888587fe101409a89831c9121de1ff8405026a131a43ac7732de9) (ReplayFast.packedGroup 6 0x21b441f487b893616e2436ca55094624f46b0928910f62584436857315fd258696788e3078a1a9496a803f12465412436ca5510da3a7249eca55127a23d4251495f8efa46524adc2df2e29255e39590d2927f4af414c493d927e24f24aacda92b2234e24a6c94d175a0b04603494d858e0ae463640818b2602024a3c3a7256e590a436c86d108d24fe15e82c11abd24f662782c918d924e61d581ac925f178ca46491b9236342a385c70b287924961bb930692371c346c749078f6e4a42475c3e32a8921ee65f88c51b59128e2518daa90db4a5c5c583cf1f122e2a251c4a3012e295441fc2bd18dd209603d8497021913a61ae8d0a8947295404b88252512128c274886d107e1ad447585791c3e21ec3da88912efe539c04e868329fa342a43dd297113a4a9c43d48eb91d64a4c49c483f94aa21b41f292890496241c2bc8e1f058620fcb5b9477179d21ee7c48b8e89d34a24483883f12460b0c5e78b291815128e52a8097104a4a241d384a30d6a13a443d8579124a4e4c5ae8d3d1bc657ba274c4a30d6a025c412891b14aa4a241d382c9125e248c49e85791c3e343c2748cd6927b2c0c2748ace92734a9c581492f9a7236a4274c3570b3e41ea251c097104a246c52a9289074e13a443d892509460fb2492c5791236387c4008803252e2494b2f8b4c90f72c0c43d8a7489d3025c4128a5504960fa416482c325de0a740358c0709d251c248dc3d1079634f243fc6070e231c4443f8826921f1d449aa48eb9f1229d243dc7d1159d20fe16482c3180d1cde39b883f104d21b61e78b8a818316040604825921e025a385c86d104906fe0df870a8f0f06fc3c34825837e2092413c1bf104d128e1ab8d3a812f1a4c52a887b1ac22bfc04b8773103e128c47583b70d52092c33e86f704e602740628dc91d2e2e2c3da83f5252e2492475cb8b11d61ed494b8dff1b5923ae7a58c6e8cff0edc354824b0de61bdc13986c32a31128e349809714aa2bfc48d881f0ee629541db86a90de61bdc31f8b8b0d9e033c33f892f04ee20843e140978d262bfc04b84a31b4a29545c588091b59128e6d280032fe2210c07481a114aa128c48888ea894729546c089f9010a01ec2518fe092230f841db824b286a522204bca5515fe1a4c04b80f122aa1b2c4888b8a926b4a5c9b58cbe812f06842d383e310865fc47de8009012e3eb436591551dba133439590d90266342a497d53926d6330a492cdff2d1a34f23adc5750e1a1d6a491c3e903421aa41de824b1e6253f48539223018a0d04a088dfc92270f540ad81352fa521ee3498a5510f6358448984032512246e65f82a718dd244e52a89131b4a4a2440482c118e5244e9448b8905822cca488c0cf213d240ea9c9563021921ee349860d1ac121de2bc8ece8d27368c6d5869310f621dc4888a55057a295448782c318de15c44818e9d10a61e4c48983d11815245616f841492271e0c5e7490f921e2952488c8771b4a242e1648a5490ef21dc6b0490384960f0c1f481a11e62429ca608341053a37f407480e712065042484c0c72a25240e2aa84c0912f504495d817a8d2736ac43b8a551206242434988971216062c42487b725ce58bc1de8d0e92172ca4161818b10924b9c1de8bce912f5884485818b2c5e225c42446938d26243e1588cbe8d2715c46b286931935242e2b887b7109216d42988d4c92132b6c483c2c31515240e4819617189e0b0c5d6490395b60af454e487790ee368a47fc7252339231e074841290ef29544638dab11fe4a2443b4901a60e0bfc9df80b1085a14d247fca5515fe23cc1db92e711fb21240c548f3ac2e31ba475cc6f1e8e3692469c53b2f35231e6d588c714a9233e6d28dd3197d231e6d685710d2632fa462c49b097d23062b98b0090f7368c52a8dab171622b443d48bd86ae3efa456c5712fe521ee43d8d60912f597c67340fb9d1a03ec084974c90f7368c52a887b1716225c45788ac91772274729872d252e5ad40ab8347041e521c16f8376915f0ee41f085f2915b5c0c2cb8a55115a22bc63980a51b5122be2b8859714aa22bc7358c6c915f029457e9615094235fa456cb011b4e195c6384897912e0c0c43b4897912e36ac6d696e515fd225e2cb8aff18de5d04b0c4885a5ce212243dcdad14aa2e2c43d8b8b0ece3302441c0c725fd21ee0c58847252e423c65f487798de0ae46044865abe6085403794a68d1f2274347485b87ce1b54048888e907b46f431892f4906f0e543ce482f8a6e468240fc57d1c111f2e09287ca901b1afc83d47cb80de05ea3dec6d72f191a3624c86b72f19034e24c97f480ab015406987b70d191d8e38494588d1b06fc1d98579215206b408e80292a1501360fb95790099176e2bc87b5112213ee94c94e6880b092c6f644038ee61c3a118c3df06c613ea0dfc9ad0f7a16540df8573080a100c3a5819b046253522ecc3092519175e1b196aa8ba30f3cbd84207896a4dca0dfc207037e2642263c3e30b5220bc38144c58b3641ea200c3c3017606ea0d8c1b1028a0254318841300da20321ffc5a9065607421c7c9130f050dde05880c300390dc630a8613175506fe0df82318a6225da04ac5a9095e161c0cf81cb253e1f84195838f012906fe0df88f3135a1ef411884c6815316a43cc81cb01521f82118c98f0ae216543a584050806207c11894d52bbe))) (q (ReplayFast.packedGroup 6 0xc60b580309077033c0688b448d83005c005970d07fd19ee8cb822b22a5188e3a8869d244502661f185a90342073428c80992801187e2ff925b0db6498a2ffc6d70dc249722e7c1a31075101e03c8fd6852b4024115903e84ef09dc30f827081f70eb41d58ae2810303ec51c85ff080e03ec04086a91dca188c14a85ce8c4717fc07d80811246126c5f18d768bff03ec51c84070b5a275424d867a8b9f03c40f790a2880f02042d685cf0d82101a2e7c0fb147203ec2d697490936296a0f8c8e9261639220f1c1e3250d07be06780d1167503ee04080fb03de07c47718ee52576188a13cc3bd04f107c60f780fb01020ef494485ad080e1de4b1a88e312f607c404e896f2f5a28fcbe785b510921edcbbf89c6842f15447ae41ef83de148494480fb0b9e588c10b80fb0c45085e2d687790102085c0f785ad2c6a14f22e7d7cf1699085e2d680fb0efa1b2c9c691ae83df4a2407d97cf010216b458b8bc90ef258d451f8b4d010203ec58b8bc90b5a1de4b1a8a3f0eaa095c36886a92332173c438878910d21b3496792890bfe588c1738257130e5a1c954917103de44fc1848f79042e458c7f1942922a5261e3548986979303ec2038b17af0e46824dac9d9136a298a360d6350ef1188e1b5966b22d517febe787cf14c50a567718f310de6465436086c3020617fc14a90a281f703ec58b8622931f1c7c4c74515895e145403893f8962f16b4040963512ef1de44bb497f8b5a1de2311c0fb010223e45e440fb8102188c2b98b1701f61aa4a7e809d2efe1edc4bf40fb97ea188c2b980fb05922e5a5b3c3d107962d9a58bcbf50c4615cc07d8b1697eb02045ef892312bf126c2d6895e97bf0ac41618bc6979f1484b0584768c474a24311808125122f7c4918bce97bf4a242d6877d13aa2bdc584868d16212f3e58888c51561296e29e918a9383162423e46238c4629ea25fc3cb1c3d020604084bf11eb124c52348ad8926270225fc4bf251202044e397cf0b2616dc3c7ce73109112fe510808189364a2404084bf15c215cc6538d76897f020452d8b7081034a2404083cf1e2a12fc1e286ff079e165c57597f3019e3e242a182c90f8e0ac458487a70f1e2ac4247897b08822fd225fc6ff115a2c3a040d28914b6020453d88f5074a15cc1e28e9d10921edc0d6809d12f62e7c25f8b4291eb02043b1c5ad11e9020604084af2512296c53d87630b7221243db928302662d4a3b1c5730a423a7442487b725364a0c0958b9d0ec6552a040c49b2512296c04097490b72211c42492970f6e301c6ff8bce81034a2404086230dff15cc07d4623afe614ae2b78af4810302049448a5b0a561a9c1e28a7b0ae60e94942884910a61edc3c9977f013a4b3c96a80f104ee09d407c838b0c460fecbff87270dfe5ef43a183ec8a574a2452d80810a565d242dc88490f6e2b8467696e11aad2f3e5b58b472dc229ba295c52b0ae615bc1648af28a575fcc29585b910921edc53d977f013a1ac45e7452b8a561ac494288490f6e5dfc04e8bcf979e11d2295ca730a5629c2040c5ad0e4a2f7c9448a5b15ee5fcc57b8081173a259c956889910624a12040ca7314e229f4535852b0101259e4b38b9c989f15c42b98ae2985f15cc2b78ad894b7126c52d4c0b8836031423a4c079ab633c4b708ae497c712fc6504bdf94261de48d94bad9a3e2eb46ce4bcfaa6209d24c3c5a903964a7c0b4816f06fe0e2c950898694b7588c52d4bc9893616b433d404f8496013a5dfca4f2dc2271a4e1c5ad0a7a270a5d6d6e11621267e062899e97132e245d68435237d2eb68c0844f1fbd2e268b6917308863f725aec1a32cf5270e0a78a3f0846435a4c3c98701660072211c423138604cc50e4b4d947227645088b3d81b25822599c5972e951b4e81f90430da6410252dc74306ce45823a1ca5b0e8634a2580c52d19692b6e16482b119952a2e509927694b71d0c52d4a7582e605ac00e4a5b86ba3372521c3571921284e6768d750e1a355a4f8c3a10d6e0d7483d434f869e0a124dac767142126ce1e888471c76214a4d6c767142526a62a89500934f293c530870d1441268629e91a08a93152451f89a08a93294c51281370a9126865308a210f16293a2a4ca6514a6152451246af85b20d2a34ec6af0d3a0b424c3c9870039266e2b8856f14a11f5e1f487d6932f0d5c1ae8ce0932704dc2a44991906221ea4c7c4192fb9261e18f949493074cd4aa392ee930312d4383440d874210324bdc6a725a925e62968d9c92ef126c8ca497386ba25c6296828492df16a41f4929f039a05a420a496797061c345a948f3919e275425148cf894611c43b88da314aa253446788f315fd233e25184710ee2233c6d1493984965c22467c8cf049611c4a4483e1094625341dd8a5512721ac4ac548cf894611c43b8894d14aa368c3b7877115fe36b44b385730ede233a49cc6b125aa027457f85731d3a21243db89391a1525b6008800702a125364a68969894656742384967893612746d0494da512253452a490bae7e462a41fc6b726f911c6251883f1216259c2bf95a50d4a1db4a34875f14aa17242e3855b287611c4bd193f5276e5d424b3c4a3107e15fc485876d0b4e171a4b2c2d9060b0844182496386da521a485cda51216358249ec20f25b51f2e3e58296907f20fc6d1486dae7e20ba41fca551ac2) (q (ReplayFast.packedGroup 6 0x1e0a4accc4b054a3252413c3a30742310a394c0e511620dcc6e6854f0ab6059c39484c08d230ef4125936112b10b5e16b88268aaf1d3c95d86030aae1a423cec36117cd03ae3be884f105d02be057890f0d460e541a095ca815f092c1f383c3033e4b541399223015e03ac1ce829701d21e7227fc1611d6d0ca639a84fe8407080c1944ee9a56a52a2772c3e304963b86072968f1b993b7eb1693c523793b765b88ed787ba376a407c80f19413b2e7228b629d8f0f646ed4ec386c61b02760c6bf16853afe37d81bf2f89263635b9076917b0f3c45e4181874a15cc2cb83cf131a16d414281811fe13af698592869d734a6c3824207adce081c1b64eb780f20d640cb466987ba19a4b2d4eb5899a0a2c9c84eaf86ae2b42171c5cd05c53aae44e92972d6a38ac0ab94d69d530f949d54ea784220da274cc145027e30ae06f80e300391e9615b8bd28d3f021c07542778e9e067c1e383e505b20e74128939f0b1a0844107847d06020b8c217869f0f4902ee1f2819f0786092c05d8797121e09dc2874ba387ca161c94b889d2e0e38ac1c18251041e0bac61581ba93535d24beb8d28931b0e944d4898d2c861ed40c48ba293534a0c1d2898d031e590a1aac36b06aa45aa190d62f15c1081e44e929707ca5c1cb5a8e531c56094c0ab872d04220c04103832108fa5acc29e89a89d2f0db48b58e9590ce0d7c9ef4b19adb22c62748c52d1a053a3e59181e7166d3a262cb8e889d1b056c1ea8dc49d171dd4b7b4e898a5a51ea743c7b70bed09261ed874b049139ee474930b0bed39de3658775235d39d6b9a93889cdb595c8d04e678d7e124c7914e638a5a319a72cc2f72a89395e3ba94c49cab14c46584e51a66a5de2725c6a31f89390e2988b7a9c8305040a4801c9c772ac4718d61718592d1615382b51901241e35b8b4491c31adc66541818302238241dc83b120d09161ae82448f9b0f043e6498d8ae626325dcc35d1cc5139e2c88bb8863f139c07b831e8103501404045ff8dc617fa522c49b14892fee2918bfa81a7164c06940978eaa025a1adc3eb06b513361ef84cc8dab0f9c36a48d589d62352710c5252bf103ee1d080fa96cf0f3c5b348f3804623ca196c0f7065931c6a44824b07c25f0c1db8c709c2719ec92b41bf8c0e06fa5dcc56f177137d61e78df4890b148c24248cb8b2a232a707d2231ef9180e1de86029c0f1b84b314e05878a1a9c3b24e03874a2baa6fec3cd07a20f3c5a24ded8ae237b26fdc0d92cb537b61d382849bc715cc1d282849ba70d741d082849b8b04ccbe94c5386ba0e8483d4c2b80621732610c52d15e9270e1de86c093130af45084951854a321241bc847113a203ea7b8d768fc304d467247af86560732317c5870b52025405a87e08a931ebca7b44e789ce327c1608c2089cf0ad41538c52866f5e64652431f8592371415e8c2a860f48f492e8435244d0b8e21788be83ff04147ed404383fe010c01f88be83fb1c742734081a79218ba011c081063e008cad940eb849620da011c08103fa0c7c125832d076e16b418186a9244609cc011957529d2301c4e183370ad254fa011c081063e07f435492230cfa031436883e1049609f419683eb00460b8cb5589231efa5adc9db942f01d6203c75b8ec50dda012c41a863d272d0b8e040832d063e07f401183b704961aa413992230cfa03143b783e114c6152417196b7052637944ec42e3895e06842d48415073a0b8c2e797312e15008e1db824b0d5209cc911867d07c2172c7d286ed12a2512ca4483691efa0c1c0028ed51ba23b147378023278d07f6040831f0b5a374cb558363131207f26e9c31f049616b4b8487749313020418f83e1076e26224dac7671371241e50a80d913b50c7e19689b51ba60c7c04046c1a536241a18fc3e30d8216a40d083b70e06591c1f9940b2d0e0c7c6384ddd9b8e27626e9cdd3065a26d26ebc9db2fae28ca6e9c081076e2f8a041c0831069371e06c8a10916f22dc8c64dc1a2a608a47f14907ab6a241a5a6c6b92595082e31d820a865b020419695b316993686121822923d5188e12582110c460cca6b2d049225e05fc8784d5f8dc249926a6c15b1a8534f666586bf1b7134ee828810520f933d62988cac8e7f1cfc28d4ce781a2033c5a14837841e20dc0c6839c865b02045a6824b076e16b4476922304e60cb4aba94e9180e0cdc24d8ec8865b02045a685ad11da4bfc062824b076e09cc1f0948912de0cb49db8fa319ce5e5411c432d9f4a2544ba841fd91da4bfc12583e12d6e03141db82730eea4bacac581fc83bf172c7d2832d03bd261e108898699cf0da4a444ce18ae25f5a66bce0f2b75077e1f0824b03be335c361877499af0f8412583b7273e0e7436286eb2445262612581a112de0314638836891db1aa47034337a912092c1db8337122223b419996292a8e262241bc2e1042220da660c20f1f4931ce7e5822921fd089e8a9822722c531c611c82708107020c9c44c6d8a5a300a62fc1852255301e2a7940697eb3f841149150969b02045a680f107c616a4045981c97c70f8cb118bc986d20fca5a6c08b2ea12cee36d91908bdf15cc2f78a6681ff42dc07f9018962f117c36747a981e25d42086c5b90f5204324c3c73b068d1cfe25a873e92f712bc270897b0109138601d803709c125ee03180672b6121a62b88573161d) (ReplayFast.packedGroup 6 0x3cfc51a4a5189fe2314528959d1aed294646282a714a2149c4798c8494a31b2c46285ad14a22d140118537157b22048cd4a51918a1c749678b4489ff13fc53186bf07b615ccbc395c489ff13fc2b98e9d10921edc46282a70b5a321455e87791b7a0f8c47985270d52008c2b981a10b5a2944bd485831c1e14ec126897d0ab23ef255ec8f300462af41568c1e957b149c2d68dc9013a14ec0458d3a89ff15cc74e884b0a26212494d87b7118a2d144798527056a35cc52f8dbb076642a43ab812b0e124e746a284ff183129461d985731c4e212494d87570e121edc854812b1096144cbf08d5b14a630149ce84ff1a6d25c625185911b22389cb0c88491d0e2942250c4a12c2913564b884d5191525c679e84d517be25c4afe8ac492e325c455e8ac925120a946214abd8b2a0a94a7b88a7115220c43c983eb11d22af455f9289016a05f4aaa8c32957f2b1c55f852708b125c61e68f63159234843178571074e164cb118d07132e25c27b1c5951ec60a94a7b88a7106223a455ecabd251230da7b1c62f15893cf626a83a5079a3cf468f4f618a6216d27a6c0bf0d525dec009476399a232fc46a8c9089ab2f7c117876315621d8c26a8f4c984b32cc65b80d318493d366688cbf0b2a0f442938de306c22f1a521c683054113562b98763148605c46688cf50f9e23bc396834d09a9290e3b185731486164c2db84931959290ebde83a510a61e4c52183ec9e9316247a4424f8dee093c31f86ce9e931c74b5984af08d24c6a63fc2a5056631fa725c56302351d8e5ef8f491c963d341f587629c973d3435383112c6a02fca7d8e4b08393d467328d431c8a2bf27a6c9511ea257f47a64f51879a0e9479e4f499ea23d245ef8f5d056636e27aec3bd07d616b435495a1049e3d74367863f29953d763bc97f69ea32f7c7a483eb0b5a3d443bd86cb1eb71afc8d74f51817e1aa4188811702360384044438b877a1aa4ad08311071609343d74f4997be08bc7a48f4d854a2a7a7a4c0fd054a32141e68f3d8d7e3c162b985952b8a41ec4a7818f2f6d2f7e79e8bdf1421139e70b92cf10921c2438e87b7196a4b942738f0515613d162b88573158d27ee15289fa9e8700d49e94f3f87821c74b63884e8a5715cc2954f3d85620aac4f64f3b8ef2486271ecd9d162238f46424f379dea351a792c5ad2e8214ec8d04f218d822122782c12b28453bee24d8e168b67126c2d9470b8cea1c2a6efc5311bbd265605f86a9132a004a395d63d0e550b4e16994869d6702f408b4da38f6e21da0dac12b036918be246862e96bb0e04a584afb9daa374411e8eb28f3740fc8db843f205d0fee0388176815302a41fd879a930f3c846d147c5823e4ea23cdc0a913aa1df4136c3c50d624b3c00995a107220e2ca7d8047148253a41369530825304a43cc81d0862302dc7c1426d878a1c74b5983110d060014136414b800e052a2c2c3090c710fee35880bf04ea4b3ca72820787f6046a0b9c5851e0902a663b8f252b3a35a40548f250d4a56740b993631b6a5acc1e895fd160a39346ca41739e4a56746b48f2501520f04b2c87090d4a5acc0b995fd2c462c146ca8b5d1b4505ce6da8f2501521a94b59959d0f8a05cc6ca8b910bee1ed43cd8207198d05ce3e280a90b123c9435283c12cb22c149fd80bd061611dc1528461198e05cc4c347c59b6a0f4479280a90782596438486a52d662bec5c88d951b4604d42bb87c495f70e8c792959d0d5a02a41e08a0b15f52d762fb81350aee56f24c3c3c12cb21c5438d86a50682261c34089c085c711bc08c417382e605ac171475f85d2596238cc5850ebe1bcc38c87130681239677d933e91574804905843d203d21f6b24887c8f032d742b140a99e4a567463b8d111ad202a4455835d075234fc1e582d5160a066c0998db50e9654ec1d487f12bd21e02054cc771a2222ac021936306ce02a41d48db51ad22e443e88d3e815316343a792f52c5a44e475582610b5202a4472916691573c944558f371ad13ce615b82a517853cde63b82b7181d3cce23a8e7d1ce1386604e8f331c313cd62b18f1e9e4f0f9c1b981c91e4e045a799ce7d08e93c967928db09e5f4f84a7081109e5b4b64a0a865c9e571adc35d8cc89e531a6ca4796d89d573aac6da4f2782ce158a792cc770576303a790c5291b052bee53b921b15f53c7e23a84770836118400e4f1b8d56270278bd4450695010e1e3858d2bc2010a16ec39105ba143a755c7412d7e00022fac5f507d91a3e3ae936483b71a3c75541d983b2076c3fb4f138afe1dc42e34f118a6656c2787c6b911851ebe2d487ae9e1b1dccb7b497d876625f2785d6930de51e6e3cd87b49dfb3bf42134f078c8a0a6a782c3c50eca5accb654f038dba469217ec2fd2d953c0699f83192eb53bfe1b68ea906d53bf63ec8efb8c924cd414d405f82ae017a209c15d08263b3a77bc5712e353bd6293859507ae1cd419485411bf13bce05a8edf1b993bc62b98ed69ddb05e486543299c8a05841944de98ede5c4a416c79310b91736128801c882704cca9b43798e860d9c88040b586e60de406e8413105a0bac1c080b50b9a10b4ae040af87ce0f0c0d0824b015d074e1a981d298b7164462d431f863e37a275bc3cd0f0537f61608c5490db16b443643218f6e0c82413c997104e5b7c15e8c4a992b0af46424be79bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c15982a516691a4e5b782a9165d1a3e24c8b6e8cc30a9459b431f88e2008c18f45f38dba1b8c46145b38e621c4227fc3bd1e421162273c5730ade2aaa26ace6b194903ae0758c8a8463149c26a96f0831f063c0c497d283df1a1475f40eb832e03ac0f795df16862ac42b98cd119ea165cbeb85b5192208c442344d5a65e16ca0f7c1ef09ce36ba0f7c1ef2b3a2d0c667857109aa567466785710b2e13fc64882d906c617cc423889111d25eec9ea8cb48be70f7ca438cd089ff15c467a97d689cf008caba876289ab30b44798ed719a10e2e2b8856f196d07be6658a111686202466840eb832e03ac1178ca103de2d0a075c19709aa4a2407591952ea60e2c0f7c181156103ae075819712fe07bc26a85ad251223cc29380232c6a14dc078838b0be6426c41d8103030226d20f7c5ad09aa23cc29380232c6a14dc078909b09ce07ba26accf509aa13fa2f9c49b13a113fe2dc88472e864a5c2cb8ca1079e070c4c4866089ab126c508438b8936281a0f7c1ef140d03ae2d6831f004603ac3bf8f2481d716b44798527004603aa0cbc19709aa0e2c3498c8b19420ed41f185ad0be608bc1f185ad09fe2ac4347869518591a3e1da96b3109e1cd43b182d906c61a3a39ac74f0342294234acb010ae633442ca85b510921edc2fb8cb48d27065c6458ad70716065c6dd86950d264a2450888f30d2a0ed439a8849105633445588ef50ae6324416c83631c9e333c96788f90e1255bc65a46938d26284234ac527197d1a4e6dd86950e6a21243db869315611cd62dc84a5155e2f7465e46958e6a1d8a349d61d18590e2e0cb869315ae322caba87632aea0f8c43283b507f20fcc0d085ad0b521c0c1c581cd2c8e03740b4832b0ac6046ca2980390076000c67a84750d2a1bbc12a839d05f2527429e87f9178d1a4e0cb8ad7191656743498cce8e6b2f7c21546938ae216b4ace8dbb0d26383c62d88491c621aa455897a906c61cd2718c5270b222ac450896191859383e2158bdf0e6b1d040008cd10e6a32426ddc3b507ee008c6d7cab11c62284256bc19709aa328255ec07b110f098c08642078bd65b720cbcad7032e2af44438daf076e0f8c1f996f70b5a02fc3ba88ed259e081cbed4daf9a2e0aa461f4887957a065c4ca8ad70fe6065c2d68e0f110e2b1468585911b5e34845ee81f110921f946834daf87b615cc2938a978d7e5712443ce0f157a2b5c3f983e3032e16a4b118703039a591c06e81690656158c08d8f9d00762f8c1b48a971b7611d41cf85730d061bbc4438daf17b1383e55e95df15ad36ee1f183f9073e4c743f985a90e060734b2380dd02d20cac2b1811b007611d43418a970ae636bc62182a317b136bea7b88a125361d6462082a317ad2a5e54b82a31505364605a848d027e0724ac981129a7701143d74c1f8e82000439a8cdc95af065c26a8cec957b065c5108197118a347a54cd59d19d922969e2896d278120a64149601294d221e44394e1257120ce4248bfa8feb31142fb8d228fcb160c3db929b2152372495694e702560274384868311a611da2c2d4f311d1080e2498ad683730a9c642419789aa065c0dc88331622161441983e30b5a080cace84ff2b3a2a7c15482a3151d080e1da85ad0406395a144c73515a1080e1da95750d7e53dc45287e50512080c54982a315410a261da957507b6568405f8247022e032c14494831521080ea7b88a30fea228494d83e307e60d3455e8c1f153a2a041018a98983f0a8c5484abd8ae20f8c2d48703039a591c06e81690656158c08d803b08ea1a0c3ac83b1153d20ceaef8585845e2b820dcc19709aa16140dc8c1f162256742d68e9b106625e429b86cb1579307e60f88c5138d307e0dc85852b3a16b474d88332e225cfc21588cf0a6e1b2c5ef87410d7e231469d4585983e35da0dcc1b90b0a307e4628a38957f15c42b78e9b1ab116166bb81b9876a0f8c0d085ad0b0a2afc74d92890856162ca5481b907ee5cfc29b9647094615745ef87410d7e231460f8d3b980a49ca60fd4c71cb12f7e1f183632ca2586a55fcabf00462f7a55fcabf0945301639a8a2e97bf2a7c15389c6957f149ca7b88a7106216e442bc49b138d20de7328b088b0b161494489cb055a2a522c2cc85054e0a8c4f744c7854e2a8a1fbc58b2952131c0dc419789aa065c2c985730b5a0fdc79f9749106e16d21fbc5730fe60fdc1ed86bf2b8a3c8c29884991b0913fe96786b10b0a5f6a1fbc7f307ee12646dc43f78fe61b2c4409190832f13fc26a8573032e0fdc1ed86bf2b8a159e2988d4e87ef35dc0cbc5730b5a0f8c0cb83db0d7e53dcae288a10a5a149c73b83f7157e5cfc636838b0546319a1fbcdab18360e2c1518c82832f0f8c1da85930ae616b41fb957507f20fcc432834d0ace25e42da884b0a2630745ef85a9039a591c0ab8169032e158c42b4bdf8b5a14dc8a9867b05061bb48cd4567876a0f8c1f981a10b062f7c2d4838b0e060734b2380dd02d20cac79a85630836052434a847326363e342b3937a97bf15cc5ef8daf2e822afc9c54bdf8ae62f744248dbd157f4a6c3db83b31b921d6404e868308ea50ec08d841b2c8e02221fbc3b507c61dd436583f7235e0d8c35d886518325f7c6a24a518b523d24381814902821e6227fc4d509fe15cc5288a6329ee229c4188593250e16b44748a5d2b3a) (ReplayFast.packedGroup 6 0x6b404e81150a76431492c869300ce09aa180c3c10d4a596438d871506821a0414d86f10c8a0c0240ac0e507d25754a7c816f02d2158c07e811507fe00e401b836b135e5a223c2c0e507d251b432e868b852e4bb497586490ba909ae13593248cc3024c33087850b5a1dfc3459194902703941f481a104960ef446d80bf214e252a3c2c2e70bca006a38bc24b077a59da349d0c52496120492c468b89323692330c09305ce006c2f2886c84d7120c24092750c92492a07ec2512929024e173801b08e2024c4b7802304d603f4290852d0a82293c57a961718cd03f62d682e70036024c330896f0b520fa40e68779234214348c480fd0b06052420d931b0e3e1c5c1a091af08fe4652304c6090cea204c34540fd8b5a1de42d483e9039a468428691892c46465438880fd15ee165424d847f10ae57140f883d7145103f62ca80230ff203f41e8847f1e0a215a330c2e7003616b404980231e7e0c3c2d68f3f14b615b624d88f48a931dfc12a4541895e4c9a187cc21147e585c731426b8b5a1df412aca452329093e24c8a5f161a585c640409387d220540a184152d520ffa03ace8500e9006e127801b01d6065c049414796c21c1459640938a4e0ed427585ad0cc20f640ae8e1b1d8e1f242a085710ae6229c3c2872d04aa0f7c16c83630a9224b44a095cd061e245c037808702ee005c0d1869701261c741fa8775161e3d640a3409386c60b642b785730ada0ed4049959d295220dc57c40938ada2bdca11809284ab1984763857104aa567479b8dbc84ab095474d83d91c361f244538ec70ae613ac7a88b1084ab0f6470d87c9114e3b1c2b78d972b1e36720a3c36305b20ed40cf8f6f028e050c9e180b129a6021c26694c704d609542f4944f125a25044a286f08cc355d42f8cb631dea2e7a295cecb173d13fe3828b96812706ec9f785f10125006e00d824f01d6065c295869309fe3b1c15585e689ff14ac34983cd0a4e16444c48e9b0556198459284ff14f526262958693079a149c2c8886518b621243db82ab0cc24a244c48b8509fe29ca4c4d2e514cd198629586610d272dc47638abf189d14ae1e096590e3a1a4c94489890a563b1a4c4c52714a226245cf46938782596438e8693136a3b1c2b782a518cd26d61e096590e3a1a4c29389b514a22b5c5cf49b58782596438e8693136a5d3a349cb711d8e103e2b78d568037093c07581970d262a74207928900363b1c0c0857105662c2a00dc3cd13a2316c1598a7900362e62207c5272512313c7638c5b16e629bc5b78849109a5f841d987b7253620745b581ab035a1d643ab812b013a1a0c38496b11636103c5b4849f00fe196c22d4693849e03ac0cb8a9d15fa1a4c2b88c7f189d1a4e763869295fb1a4c74d83d91c364a5c4238ec717f615c4bb682a518d125fe5b78b6b12fe2dd254ec24f09d621b62d6877d10d9152609583d90b2213ac763815d0a8226743c2834d0e5a547c9e59350849f03ac0cb824f0a922a7457e8b8b2b3a5d0459e4afd849e2a742a4959d2bbe128a54ec0eb032e093c2a48a9d18ae2e2c65e8da71ab22bf4ba085710b2e0ed42da97d710923b0c69c4cbd98ae2e2c6ac88c103c5315e5c588f32b5e23e462b9155197a36bc9658da89b5f315c3984a9d832e03ac1278549153a2e2a6acd5df12992a7654e857307b23564a618dfa9ab315cc6d6974116992a766ac8a9d094535666468a9dabbe2bf41548a9c991b233c436c84f10d92f7e1548b0c8e23126c531454981d6093c2a487112bbe2f7cace8c8d167b0f6459e85711bf52cf659e85730ece2c4a5efcbdf01d5315e47c8c5697bf577c06c8bdf191b1d9cbb94c578ece25e25efc59707b2070c3e488a7252e211cb2d85b90ae620dc4fdcaef093e2c32388c24f01d6065c38889fa9493124c524471181d656745ef87110ae25e1c59e4bdfab3a165ca0f9297108e29a653485711bbe1d9c6c64b3d87b237ea534c597191a507a4fdc0f1148a036484c49f5afae27d2360c6bf0d762e6a2a4c24f01d6065c36085492b3a577c4e88b9f1c86262676092ca8d8303ac0cb89d9118a2e7a2a4c989172e1524aef89d11c8627ea2a4cb970d82577c2a488f9093229a47408b388a93577cbaa85490ae627ee5a68b9e8a93164c53f8a73093215bc2a4498980462cdc360c2a9172d006e1de83a71092214c00d86c089ff378c1a684fe849f093c0758bdf05563022388c76714c9093e5ef89890e2203ac2d68c570ef2093c4fd8d58849f0ef412788f293f716b43bc83bf1d3627ec59e824f8d52568412797f69ab30a940c08a9e967b2cf42b8856f1b3532f62b9856f0ece2be262bc5ad1e7e27ec4da826d0a562cf662b8b3c93f7008c4fd8c57854a398a4fdcc570ade0ac44fd4c57ac125d146e34bdf931203ac3b38d7693131c44075819713122e2a4e8c5710ae629f2332c11b0cca045a4c4c9d116e226247ae8660965f0934579c1172b4e046a56bc3cd152d27464e88b7094a315cc2b78a7293a326241368660936b0f04b2c898b29324fea4c4c0232e9d23062b888c092ff15bc5a648658ae215bc5c247f998ae356473d8ae28e6b1a1c1d88f0e8e231c4407587350ff21d9c6dc483b8ae615bc57947f9856603aa39acd6f01d61c4418f822f15c215cc0f14731a6d61264b084711832e03ac5b882b3172d1a5612191a88d27)) (q (ReplayFast.packedGroup 6 0xfe2064cb2509fe2c52037c5ad0eea1624a2d82e700360f841da806f2c961a0c35582dd26ca00141b1839d04a203240a184c1260e07ec2368467029a0a6c24f82132b5226041a897510a0e28fc39f414d8b5a4dfc146938918da14f470940c985ce006c12885ad0eea592c3558049061e09ac0fd80c9062e0534b6680f92f9e0be2135c5ad0eea592c9b2804905ce006c00393ed04d60a6ca13944b0a7a146a17cc56d1bad09ae18785ad0eea592c355804905ce006c2ac8857038f16e4985826a80df55d42d687750e2a1c6c3ae945b05ce006c1f083b5009213349eb830b05f20c2418784f32bee071c037849f26fe215c2dc88490f6e09ac9c4828d042656a457d839c838f0c3c2d680072d065d44bd697cf0b6a21243db81c70a7a1d1a2f3c6610adb2764beb8e6b145915669bf828d010509ae0e385ef04d513ce9f6968f2b12094406480f91ce25f3c4fa89ce899b16b4173801b07c218e224fd5850536084c2ea41f5829207d4bae447d87a23c12215ce8309b20c5214fd6d51091089e99e946283fb10f492241c793ba279c2fb89b682f73684b3040fd81ca0fa4aea816f02d20ffc2b180fc820b126424d89ea80a31adc6ad4049809213ac0288f2480df1734b44405180de16b402895750125014603785ad00a2024e79f877880a301bc2c1805105ce006c024859109d60fa40d0876f0e82000404980e501ce03a40bd974100063bf40458ecd1da245fc27c84f32212071c0828919051611746e085e729a905ee02484eb0b5a14ea049c04909d60b9c00d805112460fa494f81c90ab227e404980db86920462049c4eb1f5a27e474d85830b2216b4b7d80c901f2533cbe785b5108e227424f853b2c0e1d1a037c0932aea16b402484eb00de5cfc29b805102f61de476982e70036039449181a107821a94b2c80db1d524664184828b227e454c130821f09362772049c09305ce006c03780e5009213acb9f85ad0a6e01441b5817b0ef2036e1e086a52cb2162438d871506821bc4340847d0c8a089c4964093809213ac173801b00de03a421580e52e7e014449185910ede2bdc2da88490f6e4a6c0bd849b138e0a7ca739299140101be02484eb2e7e16b429b82e700360fa403781fd0392046484d817b09061204031919b277a45fa037c2e700365aa40a1858b077e0124275973f0b5a14dc02886d107d2068413e81c9098210b4025806f00c6024c3a0829b22a63704860939f000218ec06d86c30dd627043bc41fd85ce006c02889230092164427583e90b5a4a7c0e4854f0ab613343bc83c12cb21c6c38a8341053a0a6c2ea821103f913362d6973f0a6e55d43b796fb21825cfc57b85b510924a6c3db89c7128a027423b868329ce0a7e4b88a0284df51b4345829a80a3014402484eb1e4907f61b5829e82f716b429b890a80a316b43be82e7003606842d6945b00a205ec75a83e904de160c16d84150292106c0e6855903fa1dd224fc9e11c8a27ba137c04909d65cfc2d6853705ce006c0bd80e900a21d04884800109f245fca3693bd1c2219ec8a9919b232e0c9445c417ba94e0146173801b02f60394028417b876a012427582e700360fa42d6856d045e204caba877513f2024c0bd871d2d6657b418b88b5023105ee173801b07d201242759575012627e477096ab1e5a1e142d685372e7e4dbc8bf906d213601640bd828d0916466a0bdd19701ee0ed41f5827d0cba454c33d92eb272e07ec370831727fa4662082c3b50d2e13344fc405185ce006c2b680e90856071c02484eb07d216b4aba934d2df605ec02887750b061d3c38e88d3258d014602484eb2aea27e4173801b01d2039c1da83eb07d206842d685372e7e3f8c7698697112e0a3c14593d32336454c6e0906f00a209bc0829771093e462a2b6c3b50092164427582e700360fa42d687cb1d3615b41a683632a9a529c2ac87750e82055c4fc8fad2df61c74b5988f912760324af693732e82143c07c83912f9e0c5c2da812b2ce2212a410ca93151e034c54047cb809213ac2d685372e7e1cfe522918a8adb0b9c947801a853f27e4b4c809387221f2a024c2e70036024c1da95870092024c173801b10da1dbc46780e51162577c2c788c11b562bfcba085b5022e208442440498ada16a4173801b0e7e024c43685e5076a0fdc1f4808b039a039c0018583097656742f28023076a0fa40d082e706564ec40a4854108364c6c290850d00920be4184809d073a0a2c14f849b0b265f3c45685b526162512496c5ad093624b214fcfe117ea45bc8be913d086e0a7a024c0e7076a0cac9d8814900924c6a2b6c2e7003617942b68940928b3724bdc8a0292830b9c00d80930bca008c1da83f7061e16b452d492d93d22792436c09305ce006c43685e52aea1d04772800111eb255463782bb181121b64368c8d094521b62d6886d148a1dd48ca486d834216a4173801b012623cc38180e701d221b41da83f7061e215c8c581a10b520b9c00d80930e06039c074886d0b5a14f2436c74f1c823d2242bc24f0b2a126cbe785b510921edc24c89ff149a17dc4e2473f8e06024a28bc73f0a2d01261848048902b5dac135c26b15211a4e71e8a628cc3297c15d8a0484d709ac09a8c0284d72a440d583af1765024e173801b0126198407285ad045e248c40a830111821de42c98aff2e825e2c2da88490f6e) (q (ReplayFast.packedGroup 6 0x582406580c905b24f341a6830b050a59641d18c82815b024c0e380ad1d36050c2b78c67056e23320a1c2e7003601bc0e38093015a536c1e797d70f9e58247f8872d0196055cb54842f041e03261808d46815b060454882b7153d024e04981931aed024e0e38597012615c42da88492536211c94b97d7033a064c03786d105ce006c1ee8ed72b8a37e4b5a95390e5a18cc0ab8159019602b474d94db2d5210bc1078c4512ba348c1d8899903de0a82056d29b0f6e0b9c57080ad18a9024e0c98d77038e064c03780931d36103cbeb80c88127064c049857315c1024e0e397d71dae024a056c2cf1b920974a734093838e064c03782e70036024c0cf83bf1d36536c064856f2eda348c6a9874f2cb20c3c13b83e505b21c5418580ad0bf50326a6d813d02860f74173801b1fe2596c6fc815701961cb4b54801d0192083e1f2820f0d5d03261808d2a8127071c1ee81930b5a032479f8093189e596cae28483232903260e383dd0b2e064c03782e700361fe461786a50b6a3fc4ae28df91092055c35a872d0f6e1a0406489651381084e10886ae838f064c0248b71166e0adc5914193838e15c410995df03265dcc0248e43194e5e1a0c9d575038e064c10982190ae25f5c6a442198ae25f5caef8ca7145d064eaba8049173e064c25d81c70ae20b9c02485950b6a212494d8b37121a2d8c1d897bb07ae09ac150419380922e7c10995df038e15c403786d1009216544ec85b510922134425929b103a144c5c18b37121a2d8c1d897bb07ae0a84ae28df90d0a18cc0df885f09362dec03d81930986116c15c82188327064c0cc4213aaea0b5c2988213038e5ce457580df8b0614c429085712e8212bc4be80df1a610b5eaba82e700360f840e3821305ae165c2b885b510924a6c3db97d715aa312c6e4826329cd0b5e2cb85710b6a211c44e929710925f5c0ce83dd2e0e5ad4af78e53048e056456882cf8c664a6c95686fb25361d241d994e7255a38fc3fb86070cea0b5a109c0491c8655d40e38213097615c417380490b2616d4424929b16c62e7c59b890d14f60f5c4cc94e704d757146fc86890d0a18cc2d94213809229ec5c1859303e1071e03781c7042655d4aef959d03b609ac73092971b1229844238dde84d7352c2048a30842755d40e3806f2b3a2c3c2b981db2fae351a0edc5311b11071e037959d00922e7206fc7c31cc103263fa8aca815b1cec9a8406f815a3c9403785212e721504257898f019219c4bb0808900ca076a064c06f015a3fbc33886952ec101be173801b015a5794037822f009216b44d0884f01be465433880c9235222643728831099a165c70685b4819319c48d480c9045608dc8ad89b12291032641080c903022e9c5f680d317e1037e0568f250b5a012403782e7003657944d08fef0232032c071811b0ac60b6c0b580de829b398cba482b718d9037e1b5835522d608fc466960901be596a050d7e70141037e1ea8bda815b16b41be85ad0efa071c173801b00de01242d680ad2e820532056c2e7003601bcb5583e1038e16b4a2d84af09e61484bb08671131e076ca2587752d660b3c72e82f710b20a2c08c409b84a2037c23080ad013505360bc82db28b6024c3ba8741076a0f84b5596b312764ee4341869905a200140a6814905ee094400e849f042618fc0ed826b1811053638e817905b60b7429d84e5029a41bc7418c6f04be44fa16ed6b30f9a158c07182dc89e70b9c00d85ad28b6071c03794390092024c3ba83b507c25aacb59893b069a1a0c338800509e60b6c167812b02920bdc128801d01c6046403b885903b65ed428385b90b6a15cc44945079096144c0cc42cf8e3a160c167931b08363a0cbae811b09ff3e8c04444f3ad661a0c00293ed069213cc99880e3023113ce38e84af1e921424a2c449f81c6127a266c9d117f1071eb9c85ad038e0df6aba877c838f071c1be44c1a2a619ec6e0821f2aba44fa1bec04902f216b429b87410002053447a4363893229e20e3c5ad0efa1dd4187806f05ce006caba822f009216b429e8671038e465c0ed8243046e3f8c4d8913e86a356b408c41dba712556c41a41c7af6a300c3a98847109222743db81c703b62a542fb8bb4861f177c2f08f1a85f316ec3624255a72a5cb2037c06f04a904160bc8e9e80df01bc2d687752d661c740828521108a57b45228671116e5d82146c9ed183a2024591426b8a760532082c06f0b5a024caba8049148a022c3388fe10b7246344238243252e2274bda97d9020a071c36d82c12bde2ed2037c06f04d628fcba482bd1cc509ae2d6806f0efa2682037d57500de5cfc2d68537234201bc467804902f25cfc2d68537029b202c884410593c24db44e6406f85ce006c1f083b507f201bc0a682e7003616b4a2d819f028601249ca810507c20ed41b196510b9a3aa2082c2e700360f84024810526ae0a4cb5b9306820b01249ca8143285e067c2d6877528b60b9c00d83e12d564c1c8de883d27ae4edc23681e905ee01b41be810518e657fc24d84991a9a275a082c10522a23f8489e919122fa45bc4398437123e1f6a0e3cb2716322c820a6c06f05ce006c1f080492aea05349ab830f10ae16e442487b7102a16e442487b7108e071cb838692838f29442f382b9058e2cd20a6c04900de0c3c42b9729038e50bc5fa406f85ce006c1f083b500de) (ReplayFast.packedGroup 6 0x16d44239297009233b402497ab16a51e7609485270b2212342b885b51092012427585ad158a1f940f88d02891b123409480491a3e02f4094827700921e742b78d1d1a061e96352898b1756137445f479d80923b5c5a9448d825209dc024848d2b3a2d545638ef11a4112360948277009212345a38cf11de22ae2246c12904ee0124562837d83022d4a13bc129032e0124072875d0a4e164413b85710b6a211c424889d0f6e3c9c08b938106f909de09481970092039413b959d1a423c9c46a8cde84ef09dc09484c284ef04a40cb80490eba149c5628d1f06b623ba094c1291c4215c4293859109d616d4429879304ee577c246879d173e26146bb479d89d6149c0948e210ae216442da88530f2609dc24695df1dae21745b8448d8eba10bc246885d0f060f3465c4277825215c429385910b6a211c94b89a504ee1e1e53d88dd162109de09485710a4e16442da8847113a269413b8b1115a253dc79380e515611e165708b110b130d742f3448da512577c3ae842f189a32641518be8885f282c1bf93ad017a36421eac7250a6e2a2a13bc3271621044e505839f275a04ac94480bd06ba179c1e887b100ee044c246838b054a09da094c12907aa577c3ae95fd04990f564d2842f134a2c444d28ae1134a2174403883107aa385a094c9a502525674aef8b0e82530b9c2d681292bfa10ae3bc8e96849b35d44c28b9c8253269458789a5025229ec4c28ae082532c441738ef51562093454f812908562b2a126c2a515c107864168ae082530f9c2c486a5017e267c0f0943b08ee0e441268561085a04a43d9814e8ebb03947594753817a3acc030811a8d830384a5380630231199e36086671681097612e8d708e930f9469a473f8926126465545098a12349a39bd6ff1b2d12b665281e31ae5035e3b38cac81ab122406b80d50ffa1e1c27a86fd09591ca635381728e3f177c2f093ce8e2b1aa40098705017e53f22a1c5430e2917ce1d385710b2e17cc3de8f4e8e3b160c78f471b8b063cd238bc7291de50bf61c882fc8653166c19447158b42222a19bcc31066d0136b03804c8e0f5cfc9fb4705932a5cda297d7390a5d175e1e785d683eb1c7c0fa4699816e1c5a1fbc3b907ed013e0d0804e8d2b03ac644401b85ce006a349c3e51175026604c87028d170e0cb834689a66a4e220fcce7d03f2578c9f097208cf728046538c8482770eac09d46678d82241a32bc6571a2d19860f3865b228104ee2b7813b053d18d667b80a519f508065be8b7f04022de214fc597053e16d22f3c5950bcd181e15b89ec8be715c42f945f783ce27b223dc3c72bba1a6423d45f194be034c53245ef8932297a2f3c3d1050917665cd87051741175e1ee83d919490e8e02483a28b9b1ed43db85b12f4d16ee65285071aa116ce1ed8e668b634a5c44e87fe8adb124c6a84559892633e22abcab515de2c4c2b885068a834dac64f45099cd634b2283c3d901b2124c599449f9536127c55c44fd8f6e268c0d644f389e630f41628ba489e70afc3d244cda50e2c22261c04919d9127eb9b97cd1509121e3338b7a88b7233c98c84a2885f5674587442b86aa2b42207d59d14c10f562498aea8747585c61a437d9592391455b43559c8a4a2c206430f85122c42186c4a50c690c2e24d89c8861331ac1548d9886032f7c55142f78d06001423442f596ca2e847228b8c85bb35bc6ba80a514710b5e1bb81ba84f30f3c1d185970b6a0a1413c82cf8b62211a13cc3a30b2e16d44d982bf1a8509de2b8856f18d109c624384fc84d7394cb5a8e2b0e5a394212ece6b1af108e62dc85b5094a20ea10cc5710ae62a820f7c2c3057a2eca0e3c4cf08d1064e24d80cf16650536bba866e8287135c215410597662a44b0e89ec80a301446aa40df85720b0c62a40c9857e0aec4f1406f84960782024c06f077a0b9c00d824b009216b406495a10d5223cc011827925aa4a3491180df02861de47718ea9020a0d520a1cf3104960f84b5585d7282208e418482f50e8214442b287070681037e12586a9251a0ef4b2c88f90aae0c2418685371dd9032603783bd05ce006c12580490b5a03243ba95b30286037c47980232a5a04147718ea881bf050c2d682e7003601bc06487752b660ef412580bf2f8609c40438ea91dfe053474d916b01be060475740df832635d406f8ae08327313c2cb97d70b6a34ac4428aca829b5ce4024806f05ce006c05f97c3077a092c13880871d5216b406487752b66050c0a68b670b2e064c2b88ded2fae0d845f24193828616b4173801b00de03243ba95b3077a092c05f97c304e2021c754814d1dfe366c2b7853d2fae1e74909414daeda26a20a1c5ad05ce006c024806f01921dd4ad983bd0496050c479952d1dc63aa42f8414385ce006c024806f2b660ef412580bf2f8609c40438ea906a903261259521259e1ac42ec96aa812757146fc965b2dde3fc2037c19301263a6c0a6806e8127024c03780490a62390c0c08aea8127064c2b3806f85ce006c0e3819d0b2e024c0c083cf00de1d242b883a708b237b4beb96091bb63fc4424834d06c2032c0ab929b1c7e3bdc72f80ad1522536cb54842f1be23522056c6070f9e571431986fb0cea1cda037c1c70126060403782e7003602b45888e9b29b603242b78d9c8193060458883bf2fae582406596a9085e165c1e78ff102ae)))) (q (q (ReplayFast.packedGroup 6 0x225c2d68e8b060115b64d28b10885f06e400d8197032615c421783cd1c3e2c42217c5710b262b94b1787b70ada5e9a1c7cebd2c5d06e6256801b085e06e2184c5f111e628120dcc01b032e064c4c9857114a6356c94483cd071e0c2450593ad1df21a0c094837f10de34ec6c941938036065c0c980f70fe6222c0dc959d162626944798838912f58bc3db88490b7506e600d81930fe6222c07b8197112e23cc0dc4897934a0ad4586488ba512222cace82a7190d222e9448b449073585c643483387c6162c1dc930729520bfc45247f383261fcc07b85408fe7064c00d81971aee3adc2abc80710623bea2a0c8f3066d148e09b85228327006c0cb81930a8215ccb1787b71092155c2ddd2871b7115062a08b108aaf1fcc6de4541832612b6aef8a628327006c0cb81931aee3adc40187b72c5e2c420c9c193003610be53181e38c5e10ba0c9c01b032e064c0f1962f0f6e200c4248eb71ab60d8e2c988e883c7217c00d819715f22b941e685930a85064e00d819703c657f42c9819283c7006c0cb859303c5064e6bc81931b3d078e51e8a5303270f342b7854281d720ccb70401b81d62d0c075801b03c60d8c2b884ad06c6078c2a0819301d629ea1b1c0eb00362d4c0c981e30b2a03ac1b184010aad0d8e0c981e301d616ec44583628b77139c44b43638326078c1ed80eb0cce253c79188a11ce60d8a2abca6f09cf3e3cb1744ad8b662d220c9c01b01d62d4c0c995df03c6165407584ad075a139c5b844ad895a078c2ca80eb03261004aef8b730f4a53dc34788a7106216e42988b6889cf0d7440644ad83c6165407581930036139c2568557169607c45354557932629cc2a0cf8f10ed141e44e94f6895b15c41ed85572bbe16544c984ac89cf078c1ed80eb0036139c52885070a82155e5a5852d152d15061ed85952c5e387c3da87b7113a212473288e917022dacace8b848a0f29441ed859514d629cc2968543169a29bc44b8a7889cf078c07581930036139c5aa8b4b0ade14b45a686c916a1139eaef83db0b2a12b42b7852d0a8625fc3648b72895b2dac200c6bf18a5078e5cf80eb8b2e078c07584ad080215c426a81e31562064c0f184ad0802139c2c180eb0b2e577c05e850719422f9c5d888588a0f078c25684010ae20f746ed8cbe89cf03ac4c98cb4880312b40f180eb0b2e10042b984d58b9a58ba200c40103c62ac2200c19303c612b426a80eb0b2e139c1d08be706ba2004403907b252e20c428387a5195e100446b45079eaa14c439f85b889cf577c6518c970f4a1cfc2988839193d1356075859709aa15bc273838b2bbe1b2464c89f1196513561ee80eb0b2e13545598aab0a8639ac553959d155d13561ee84d5196e1b247358cb289ab165caef80eb11d2150c423886d09aa4a5c3648540895b078c07584ad19a615c41d68507156a04cc72a829e8a0f078c0758193095a334c2cb95df0bae32941ae8e551bd912b60f180eb095a2ad42b981812c5e32943db959d10924a1c66644ad83c6064c07585972bbe32945f38807106223a465c87a50e7e235c65841e38ece078a1ecc8471ec1078e0f1857100360f6445c850687b3064c0f187550aae15c400d84ad07b2141e2838cfc87b30f642cb83ad116d12b6aef85ba84db264c6ce41e38ece12b400d81e304da348445cd62f12421ed2136c1930ae6567413689510b75078e2b981e31b7112b63b38b110ece12b2398c0770229150e1d08972895b064caef83d90b2e006c25685430e621e9445c8d208f4b02f43d24731817a1e946bc45438326577c1ec801b0e6222ec2a18d068e630f646ad85438ade14b46fd44ad8326577c00d84ad11761cc2256cd730d7612b424c854291770f642cb88b9874222de1ae80d92e8d1cc61598d1a8327064c3988b42916b276c5ab962f0f6e21246ef8b7e912f567453e480f934a2d1a398c80f118a1cc2407c193173d1cc64ec81938e62203c508889707ba333c2b88192912f203c66848938ae2333a407c89312664a5c4238a690e631cc440783dd142233d478a480f8e623342304c0330c111cc6398959d112624cc3e488a70562203a449c76714c521ce0758cd3132632e242fc5730ade2be2398c731168621cc462885e911715cc53d48738e622e7a42fc9d90e63217c3988cca90db03ac651899319311cc643688090e6121b6668885f8e6223146dc82b50e6328443b38a5f0e6223cc1548a048e63149c398485986ba15c41d08597079e37d41c78ded02ae1a0c5e745238ade2fec2558523176d215e51d8993146920ce3db8832909f15bc1d088e9050a21241ba87f12e3910062498caf26d62df205dc4011d3202ea069c04901a630e2426c9f301a6288a422d62f0f6e21242b992871b6d20f60948d0a905b339c6ee4821ac46128a40ec30f15fd06ee9f09573037520566028a629027018c0bb47ff86d202323fcc3e32a9d1fd6b0f93f28fcb0e04bd947e1a7122fda3e6c7bd0fc11f2e214956500da07223dec133026e2b623d9caa1158e079c549448d809233ba1b9c1290d96123424c8197134a0dcc27587410f661aec18792668f672ad41938aa486e704a4365848d032e269429385ad06e61ec435d84eb0a7610a4923842115d51ec64d28ab08f3b0d741e68dec891b065c4d28129161109de0728f26825304a413b848d0f3a577c29385910ae2) (q (ReplayFast.packedGroup 6 0x3a4073802d177a0bac018841482ab1c5c050c5e51ac500b62d6877d2e9200b438b85e507a900b62d6877d147628dc73f95352c3e1b140aa402583c2006c2d6877d1472159c6ba80bd01360c6c0d3827d08f639fcaee88bf0c52084438484dd09b63a64175804b245e41f401290c5011e00b4050820c83c32dc40f0976d04b9078604b85ad0efa012473f95dd2a6a587c35582d105c2355c0e9c01b07ca165402488e912c6211a089c097064e044c69595fd144d044e08981970035044e08984bb012e0c9c29384eb0092006c13e85ad0efa093473f95dd13aa11ec1e380430e1218a41088a39013602f49fd82eb26ba1374025907d23a20094917802d0c22105a089c01b0226065e51c87171ae9044e04b811316d60574028c05120ed044e04b856f1db9025e08981971aee577c0e981e1012e0fdc00d8303173e0eb42b8867b0936062c067884925361d646c59773157907864c985710b16149c62d88471096227428981e1046214aca5488eb1a9204ac1a6938683c3006c6ce80d104622e7a0e9c4ad1aed065e08985710eaa35dcaef81d3032e078404b88f307ee126c2c985b7108e212494b929b043202942ec968d1a890866bce8c4b2fae2ce20f0c3ad0ae2164462d884925361d6434181e1014a36e20f0c01b110632120cbc1d31aee577c089875514660d4c18495df0bde065a0e9cd772bbe044c1d685710eaa074c0f0809711e60fdc24d85930b6e212494d8759190a02942ec8d87019e14c455e41e1932615c43aa801b0b22149c62d928910924a6c0f080d1043208c42ec421984622ce20f0c5711b320c3463541d3abbe1d5452f83092bbe15c462d928910923ae45024113822635dcace8dbc8227044c6de8db9003610141608c84832f162c29381610b72212c2898ee88227298caef80bd25ea35e2068c3b91201014e12583e5121e0d0412583e5121e4bbc108869f072a09ca00dc2190226014c00d81971562333cb1787b71092062c029801b032e08646678113156203440f08a11025232fc3fc962302ae324467a81d283c3086402985ad0d9607843ba88e1235d086610c80f70226014c12488f31c75092600d819700a6044c3d8421981a256740298a110e7e006c029811301a256740f08373197e2ac466596230ae61adc4738c9083c3044c029801b032e2ad46668573071d044e089849b0036065c17380d12bbe20cc1dc93bf0b164c141bb83f700a61d8cb0d80cb02262534293809d021a01e45e3411381a2577c12440d180a6006c0cb821901a2217440187b72c5e2ac400d8219022603440f0824903c60864089805316020bc20f0c01b032e217440388310b2a126c02988930b6d044e10c811300a6006c0cb95fd11e60c7c42e88071062284467a887a82274a240f081130252014c00d819714220c7c2ab885c863f014cb9e42f180a6006c0cb886d07160a261d0858883c3044c09480530036065c6528a1507420d7424d8e171092214c3f887930f060dd419b890905e2508a089c0530036065c2d686cb0512044c2ca831f2bfa4a243bd91af22aa078431783d1184a0e2c2a1431f85120c7a089c28900a6006c66183212bfa18bc089432180a6329466682c914290a2636580530036065c2d685910a4e0a2419383212bfa282c3bd839f235e07841ae83d10bce37b41c580b519250c8694482890a4e014c00d8197141e126c2dc88530f262174650428980a6006c0cb8ccd194a38941648853142a1e4cafe9289081a256405a81128493014c508421980a633420f0c6b7193d044e029887281a33284029c0d1118a03442ca801b032e0b9c02981132b3a0a241908129132a1b04200858303c253dc45087b72c5e08642da85b30a422b9c3fc84af0e0605a420842198a8e15c410c88c10492588c56944118f32158c270811a83c307840684401ab3a165457b81e10b6a53dc45087b72c5e3082190c5952f9e07842db94f711421edcb1788ac8513014c089959d003603441fb95df14aa149ca7b88a71062316c2dc85711491044e06885950036065c089840105110c069a086f0851353dc19088a0837316d42dc85730405044e00d811303c60a22089c0d10036065c0dc81e1022653dc454879310ba5d22089c01b2bfa03442ca81970b6a044cbb641e18a0e211a0dcc3db0b2a06e2029c0d10036065c365805309ce20dc4538831099a07842d786bf2321078641b88a7106216e424c849315d1014e00d81e107c61b2c06883db032e0b9c2c583f72512577c1dc94a9260a295441986bf275e0bfc9df80b10a4e12ec4a783771052466c453804b1fd2014c41891770b72124cb958411046a45120f0c0d10036065c18084e7106e078445443018d9603442d682892bfa1dec7ad428981a20f6c00d81970d7e253c454879310ba28e2136c8571336374a0dcca4f0ade150c51c419391aa1d04000828901d634ca068c01b032e064c0dc80f701a215b447984c72c5e1edc47e40d18372006c13683f725124c1c6ac809d0a4e126c068810d054e01ec631426d837203dc2a0801b032e064c2c885270f3a35da0dcc01b032e064c1d6857105ce06e4217830104da17c409489950d821fccb1787bf11361d64341871b002e002c28c8dac8fe72a8c1518a948be315c42c989cb2c5e1edc4248f61149509b600d826d032d0c0621781b90036065c0c985710eaa) (ReplayFast.packedGroup 6 0x293a100c0310b2a009442e8807106223a40168b828063012400d81210606010c1e396590d4a1d54368803112761c4cbb9826c8063048436483c72cb21c24016802512f2097401885b909360d8c52940318242093436483c72cb21c2400d8303004a0e841ae858b1092214c3f8879307da08041ba94f92e3a03a4095803084bb0d745c38593026e213a126c3c702425964384804900360c0c02186a50eaa1b44016825d0a4e093449d871304db0d04028425d929a1d745c7424d8a463672124c0e72d5108c651f826c8433294c4c98a64840355540cb41bb93de0b2460c41978092209c519402d804a0e841ae801b0b2e0f3cb2197471002032cb54802d032e02f408a81bb12d6019417593fb06fe1a2a0ddc02d0242065c3d2802506ba0e84b2188071062165c1e797731bda16e42498d8c832f00b4090801b0b2e00941d0835d079e5d1c06596a92c8620044c283eb129a065c83d86b5037601242d6842a83770f1cb2c91bd0d02136c1758147084a232a0cbc02506ba0e84b2188071062298cbb9887a828f0f1c3af402d803604841818597004a0d741d09643100e20c44748801113a0f3cba380cb117a26142c58049032e02f408a802d2bae25ac39681bb0d92051c42c874883773194382955317f9065e01283cf0b2e0d741d09643100e20c4474801b02420c0cba388bd032e0804012835d0742590c40083eb0092006c2d68e9703764bd43bc4201819e28a20ddc36d0d25065e63582bd14a5051e012859706ba0e841e79747019602f4b218801100a144c00d970707064fec09581470a424cd446541478e620662090c02507d6012404bc5ad0efa3a5a016c0250b2e0d741d09643100e20c44748d9c804b006c0168025012e35641fb81470606577c59b820113b1025e0dd8197028e025c0908571004a006c293832718b6212c2898b6303c30ee42c594a911d60bfc9df812b069a3e8429a41bb832e051c04b8121132600946998ef51ab20fdc5c14197828e04844c98025003600b418195df032e07840dd80d104030ae459141bb8772577c2c58049003616b45c183f72d425cfc29b81bb0e8e300a0f0c9d901a2293a0a3c121012e051c0e9c571194d051e0a380250242577c2b88a2f2f0e5f5a0a3c025024215c404b8ed71ab2264c1dc95df194e15c42ca801b149e086442397870b69048601680250242006cace830318360ae46414121804a577c207802d804a577c01681210eaa051c29385311ab223cc1fb81d304022cc20e9c1210ae200b46538096828f04841d68571005a009404b8595003616d4150884710921a0c44e929b110607841188d5907ee10240a381d3049108c60f0801b004a04841d6809705421a0c4418595005a0c9c6a180a51891078609083ad012e006c01282a10d06220c4c9802d0b2a102400d8197014a365c0688b96832f08c46334121805a0094aef81210a4e23cc0cb8c7d057230520cbc121005a00942938d5907ee577c47980971012065a090c02d004a025c0f081211a863bd46ac83f704932e5c1eb8f148243006c090802501a20784016809708122e5a0f0c1e1005a12942dc8847113a009404b824907ee20240e94249804a577c04b894d064e351c04b80252bbe2534193801b080a0b0462441e18242078400d8097004a0ee401684a50b72211c10c832d058208c60688b368433227494b858b2a725ad4af78e530196055c35a872d2d5224f4175803180620b5a0f0c121005a006c04b8025094a0344aef894d2512102c0cbc2c1166d048601681210a5a365c01285271ab20fdc04b88092ea9048601680250772577c00d83e1012e162c02485ad032e0fdc94494a9260e0bfc4a68151278a0c9c09094a7039a15742e7828b03c2350c1a593e12d421cb429b8fe30e8e042c2428c0083c34a2416082c71765074eb6c8b62832f065c5cb9289166e0b040164197805a102404b402da5120094aef8a5d14020aec4f64025805a00943aa81558b5a25da089c07b0936221a016c567003600b401283ad012e15c43aa85950b6a0a844238683113a28e43ae85ad0ef23c2c5b8402d804a025c3aa8595005a03dc0aa852711e6044a0aac02d01ee00943aa83ad012e165400d82a10d063d7c089c2dd18a900b601283ad012e006c6b78a39017a159c15086830d0e31541e192d4804b35d4016801b004a0c0c3688049078e1a94b2c804312761c4c1a0856700a346f426d84bb0b3a44fc8cc8609233500b601280511aea006c01680490e860d9c24d9160805b00b43ae8a38805b1b2401640519aea0094089849b1aae025c2ca80f70d4a0f1cb2c804900a225340cb815529f2032c2d48171109220ac42393172e921c242b781370992152c2548491091e1ad420f851f0e721c9c1b886f0832f5d2443d4155812e211c94b8dff16e1044e012801b012e065c3648049146a274c4ad81d28143149c2d6877d1cd9014638485231aad00964af801b022600940508a38804b01440128097147205546b88d2b16e6056c4c64155809202f445f85ad0efa0d9c3a185671cfe136c9094051804a044c04b801b00a20554050d5fd0141055651b8a27146a0f5c2b7852d0d6e5712028c025012e01445ac8b6f16d61a3c35b856f11cd01460aa8e8902b601420aacd230ade1422016c9d3144e3a2451a40258226025c024801b004a055451d8a5529f2))) (q (ReplayFast.packedGroup 6 0x4fe2b981218f1e16d2075c02d0b2a00940758c2f2f9e567411c884b0a260482075c02d0b2a16d4425851301d604860128af5004a04dc3fd8a9081d7009442487b7177d034614497cf015b21744c8880681432694012814f09d600942d6853715ea04dc86b40439272006a018c02515c100b6012885f00620e84021802d11e6265c050962f0f6e200c20681968143009456a83cb0b260a12016c3a1004a217c2c8802d07960d3a021c03107d6009442f804311e611c4b1180a12c5e1edc42485b50b2e5eb4052c2bd167102864e582bd154500c6012804311e60144ace80310f6e212412785b880a300945728a3d18b2164cb0c4043804a217c2c885b510921edc018c025175900b60128ad501d634da012c049004a051c018801b0eba009402480a116a600c405e95df00920094021928902fa00b402887d1014a02b466f8571054219a434182610f4502b6052819d0062577c024802500864a240be8051005a0f442ca874b00360f9405682a108b237b412d8847069a0b4a056c01b015a00c4094802d008600940248d0d174633ec42388d0814b00c4aef8049004a010c944817d005a01443e88129003616540568c41187230cc22c8ba3108d02869448051004a012405280a116550296028802d0086009402480d1014a15c415f8d1881a34a24016804300a200940248c3d0be63102056c02500923a4402880312bbe0094024804301a24a240be813f025205541e88e370bce21241ab929b02420a84aa58953015904860288049004a010c06880312bbe4a240be801b0eba05542f383570b2a2d54682812119bd0556024802500a2310c15b8bd8827f0124012928909e60142068c56f0ae23412052c051004a012400d827901430afc5a840518062577c09f4043abfa00c6028801b00620c0c0128049021a010a028c051004a0124050815f005a01440128049003613ac05280d1183d029605281550085057e01280491d220144012804901420294016801b00620c0c368805107d200942c5804904fa16b4275813f077252a417f87250a6e4f140a8919d1da644240e485cf02be0a3c145919b22a613040eb863727fe1f6c3ee87eb05962f5c1d882a10d0a06fc681413f804a130a052c031004a012454c4031804a012401880a50592345a086c2bd187d02960128049021a02944f9410d804a012450f82bf006102960128049143e00b4018801b080a288c2b8868c8063014401280490062149c050c94d07ee33b2018c031021a05bc02880a1129a0fdc4af40a1806204340b780510036028424d85b91096144c0f040a1821a3bd4018816f0b2a00940248ceb19aa04fc61a80a5014233ba09fc031021a05bc024802519d612942dc8847113a006c0288249080a031ca118e5b19de04fc21687d72b76156c1b78a4326a505be02880250092006c50c83f701a2253477a8a16821b0094024816f144900c60128049021a00c4293852d11e6340415f8c36806300b42ca810d031600c4423889d057a0b0c424929b004a01240e996bb1879074e012804900360f0c1258405018e2f5caca8ef6831704340128049144a287c50e856f0d190436028802500920434293852d129a0fdc672410d80920094028801b07d2010c2c5818b07724a24a54849b260e0bfc04e93c50392032c0868079174a0b045e9418b80860124012816f0b2a16b467584a503161dec67797f5186a008c1ea418b808601240128ceb003610141608c3482df346c94482c118850146024802516a600940248051028f14c467c405180a20f3c78a804280a3010c01681d300a200940248ced2b3a3472090c3dd003615bc29688e9059e0a12028c043005a00940248b53004a01244048d16808700940248a208063009402488e90b721294680402d804a012468f4025803600941ae8043005a1d7412480510b2a0f4442e88011006201c44e929b1062575c39680310ae237b4aa58c5b0a421c244a69725095e05bc175945880630094028885d100e20c4090803103b621ea090c01b005a1d740188a6080a3006c0908303004a325400d802d0eba298a016c043024200b401283a106ba051c05e81290b2601441e8885d20f6200435a889d2bae1cb40c58ded1e321484298868326a650ec3788b77288e14549a0418b804a014442e8807106200c401688df16f9051e01281470b5a0fac0188976828f00b44ec4051805a2e7a021c03100360484181802500861d74028885d100e20c40a3818b0242006c021875d004a0c0c01880510b2a2174403883111d2366a0a3c0510b2a0f441f5823080a308640288993057a31aa028c2bd190d010e018802d004a0e841ae886500865d542f340439742264c5c3403180360484181802507420d741f580490b5a010c018859510ba41ec40088070d6a227441886812bae1cb410087a5177a051c12e894d00a20fa412485a907fe0cac12680e92e4a58a41b380850a424cd49a08221125a16e2028c12104020094018859506ba0e8483d86b50092006c1818043078e596435287550da200b4721805084bb048400d8025006216541ae83a120f61ad410080490606010c1e396590d4a1d54368852700a109361f4842d04224b6c48a834a84030094090801b060608043ae824d1cc60af451f424d804a00c442e8807106216e424d8025006221744038831003608043ae859511d2) (q (ReplayFast.packedGroup 6 0x1bc61f83af250e13f442440a5814a00b45a940a5805a345c01880450ae639aa050ccf103022d5a021c0bf0cf900964888ee4804701140509617004600b461f40238046029406880b3004a00b4011804300365af47a288f31dae3bd43548b5500a2337a059c0a50046010c00d96bd005a034469040a5804a00b4011804300365af47a288f315923b5c77a86a914d62adc028d2230165008e01680450046028408680d48047011405283b30ae6066c011874b005a23cc02883d12fc2149c5ee847d0f9e0a8442388490cea1ccc39781d9253621fc95640a5805a0294050810d008a029405080d5805a0e8a052c0450046010c016801b11e6029406a86ff16a6258468e40d58ae633bc76b8961101d02960228043005a006c50c8a23030225844ec40238b5a0094021802d003628945648cf10dfe2d5cb0b8c43004625843bc8f2480a300b46764043805a010c3aa80d50b2a014407580a501fa30f4250863481fb0294028804301d600b47a38c3e814b014402180d1014903ae02880a500861d540168a1f01a2213206ac0a5008600b40128a251592346c7a38c4301a323cc2938120814b010c3aa85ad0a91010e01680431a32288c1638bd6808700c42ca8045005a02840218657187d02860168a2080a300b401289bb15860b1c5414045805a009456240319a3e00b600d802d0a42014405080a501a2160c018962f02661ed4a079297113a1c24ba084af04d6138c26f804501fa390a068c0a5014203442ca962f0036014401696ff2e7e15cc2e685e5170503464bc802c814b02842b98051014a2114b1780d11b7a165400d85e50b9a2e72068c1291b55029605280512b3a006c01680a10ae60344b1785310f6a1edc44e884901aa17942dd80eb19ae3612075c01b0bca164c1dd893b0226390a06ad287298503462b9801b12f25cfc2ca85e509aa5d52028c02d00a215ccbb985952c5e1edc42485b709365e1a052c0d1014215cc052803081a3159c01640a587a2387a050c02d00a300942988aea80635dcc016c02d0ae60144068402d81a20284018802d004a006c06a8ef515fe179405240d594da179406a8ace81a30284018802d01a2009400d8a7f0bca2c0c06ac30f1021028601880a1025e0354097802501d621a4beb412f8b2e06742b983ab02760a7c2da8139025e024c42340d581420354ace802510a22c2206ac0250142165c01883670e8645842d88801108e21740dc40a1806200b401280a101aa2b546708b128143028406ac573075604cc14f40a1803601bc2cb802515aa2a8c1a98e6102b60ea494b8df5108e2b942dc959d13f500c60508595027e00c2049c89d252e1d2c1ee95392d6a57bc72981d901a900c60168031012502b605f92fe812702b400d4031805a0284018801b004a214458487150e0a024c2b887b3227a124c5764093814216540188147012612ec1ee819d0e960c6cae28df92cb63fc4319848902b2535437e874d2f89024e01280310142051c57f8af70125051e01288691dad044e1ee874f07ca4a5c44e97070ed238ac1c8839704a61cb410885fb05d25332018c02d003601bc018959d004a2a7c082cb0905762a42018c031005a006c012810525c22bfa082c0a1005a009400d8105074221741ae8807106216e4089849314e1044e1e8836d0be9041600d806f004a080c24f4031805a02840948595004a00c41d0835d02aa41ea07dc53721ad024e1ee801b0b5a37e47f880930e5a055c29e94e2815b09dc052c02514f5028606880a0805b02b42ca813f015a029401681050b2a051c2b885b5075a128c479884b0a260a8400d80fb07c200944e38ad1153e05bc57583532f0a055cb538112820b029401680ad028e15c42ca85b5108e22740128104828f009458740fb8b2a009407d81470ae216d4429879315c20d745e64147804a051c57140ad815a0282082ce4515a100b6082802c8243006c47983b7110a389a082c57300a202b638888d880a31654090402d815a15c40168051014216542da8849004a271c1d682a10d06211c94b815f153e126c3db97232f9a04120b7c025081229ea0afc025003623cc91180b30f0d02b601280a5161d01460288595027e02b20a3c85d100e20c418585b8815b02b4028c0a50142051c4d288f309460144b1186ff1169051e51e8147134a20820aac6b7161103ae0128ad0814b02942ca813f02aa006cb5e80eb0086057a0aac0a50b2a04fc05280ad82aa02b40184155804a5f3c14489be81d700944e340a5804a028405280eb02a9029605080a50ae603ac028816f057a12fc625416f8ae612fc51940a581420094052804302ab2364ace824e814b03ac02889a508e2588c0a386ff0149051e0c089da81d7269447940a1804a2c42016c025005a2bdc05085950b6a21243db962f004a2bd4016802501421e2c58740b383420f9412583b725fe0e7406280b305be1054660801c814300b405080d18b2604fa050c02515f2264c589402d804a00b4068802d0b2a028409f802501d615bc61797cf159a56741eb883b0472211c44e95ba81d700b405080eb0b2a04fc47981472b3a00b42ca85b5108e227401280a101d604fc479815502bf009454f82c1161105564de96d91389051e0128a9b07521e12075c4eb004a064a050c02d0b2a0094050813f01d60fac1e8828908e25f3cb118f1514a1) (ReplayFast.packedGroup 6 0x14fc3734485a97e1e7a23ec6e124a61b84221905c88f70fa400181a108f6092c95d8ee088f73734458855b0a9e1b4497580a925e61e8422ec0e502311166054877b235d10be1b982bb05090abe15782a904f1105635c888086230c4409d815f1a9d0c4609d82b308290c1e50487fe82bf210c06e815f0a325fc420a957f0b4e068436886cb0afa36fc281850d000615ac18886d10ce210bc24a86bb060e48f492e84630076110c369442f85523182188c0030a32068436883110ce211a418382af17ed0c1e35d8495060d0c461db831117c5057e20a80151bee210c065842f07c61f2c0af442f9b562bfc6d68d8107660f6c24a8795107e0aa4341845d18de15f4ae1415faafe1b44365884301c237dc00a84150d7616640af8d891b162bac77782a91142318494d80bf29ce046c341957b2fb51056abf86d10d96334465684951c710fde55495b918450dd61ee97d086df0d7ca3341c18b460f74a3081c085f316943b9874485a703f40f380d2853f03ac00a817c845704cc97e842e8403177cb4a418da66e0be20b0c15d02c22d820b6c1a301c6158c05341679cde37440bf8e9282c71dccac3413d814e06341cb8385000a1a0c1398162824b3d4c6f7822b1bb100561fb8014818f00dc01a81b2802b11ec1f1860d0772059ca538817039a153c982803d002a37a406388c7082a04f409240c782ce0f8c0e6854f260a031c30695df008a03f415380a0802b577c3069289002a05b4100829f054e0dba0b6c60d002a4a24aef816d05a60aa41ba416d8c1a4a2400a82c1056a0dca00ad28902ce529c1f181cd0a9e4c140488817007a577c30683b9118e1054b508015027a0a2c9f085370e0e11620b3c16702da249223dc60d03011166bb2810c824b14dc38383d911fd00561f183b9033e1164aa681cd024a00541ce8555295111661f183b90a9e15742e794a8885f0b540999700869f0c3406c834e82b31de40ac442d81521dfa205c25d04f20afc11040b78c2e187437b402f877a0e7434b802f016e102a20bd75727e510462ff861f0dba1b9493c440f83e20abc050440da37608a47fd440b870258c2204c0bf08ea54c4bed43ad88920eb2109c3e50e76084a202c1a72df1006e00d8af08803006c4c343ff80363caa1f7c01b1e7102a600d80a884f7006c13d43d980361b7a1eac01b0fa50ebe00d8662875b006c25343a380362e521cfc01b1a810e5600d9362871f006c356438b80364a521bec01b14550dd600d8a0c86e7006c614437180362cfa1b7c01b14ad0d8e00d8b06869f006c647433780363362196c01b1a490c8600d8d7c863f006c6ae430f803629da186c01b16bd0c2e00d8b4e8613006c5b642f1803635aa174c01b18750b9600d8cfe85c3006c67442dd8036344a16bc01b1a290b4e00d89fc859f006c62342cb803631e2150c01b18a10a7e00d8c748513006c5e8428580362f0a13cc01b175d09b600d8b1e84d7006c5f0425d80362faa12dc01b1821093e00d8adc849b006c56042498036304a11cc01b17fd08c600d8a8c8443006c606421980362ab2101c01b1975080600d8cc483ff006c64e41f1803636c20f5c01b1725078600d8cc883b7006c63d41d9875e24aa02fc3dd0b460bb445087c31ca60704396805e83af0db4433886121a5074e0bf90de83930f4436340538d061a8c0028052837f0024003869901e906e62ea829c8357169c4478f1d0c41065e15782ab146d064e0ff906a8317006c1f7418180363aaa0bec01b160905be2cd874b033615e42ed9297113a5ad4a9c8e532bde13d424487fc82bf108424a923c824304846fe8d6e82b3006c36f87252365029600d80a482ab006cb4e8044828f006c97c413f80365bca07fc0ff0206042c7e0413b8036360a09cc59f101904be00d8d3e825336dc60d8d890cc2320a090c2c902270af463e410d8036303a07ec01b18ed03ae00d8b9081ab006c1f78a5881a7006c68840d18036359a059c2b314b90296b458a588143006c663409780365b02024c01b1b29011600d8a588087006c6b44031803635b2016c01b1b65009600d8db48047163470280af05ca013a00dc049003600b40118025025200c42f28d0a8063006c01180250062010c0228573005a025c1d980a50b2a02cc0688b2b169214c424985b505424c2442486830e121edc47880a11b91034602280a50b2a025c0f883b30ae6066c01685cd035604c40968093108e15642db40b3808a02942ca809703e200b468140a5808a025c1d9801b004600940188043025215cc0168b571a1e310c2cb81f11a0e160c67e8531092616d414f9309109204ac38487b725364c6c6e494e7014339f40f540978036008c0128031008656740228573033600b45aa8d211882165c1d785850b9a06ac098812d01260f6467d40318046009400d8031005a179441e4031808a00b41be8045005a02842ca803103e20ecc2b9819b168e17340d58ce3026204b429880931c5100c6016804506fa006c0128023005a011405085950ae612345a3806f0d4a173461a8e192f710096011802d0036029401885e5004a342477a827719b5009600d8023014a025c01285e5016600b406880d2804b3734458855d03420092068c045006202cc1d9802d0046006c04b852705421a0c34380ad187d02ce0168d17005a347400d8023014a03940228573005a))))) (q (q (q (ReplayFast.packedGroup 6 0x36e00380e301b612f216bcefd2afe55d41f083f90b920e0c29084e702d508860b187730de60e0c37a861305323a9c337416b8af20d34098816b17aa2d4c6858cf902ba01fc0e0416b869a04cc0b58e8f16462e2c5bd807f08424384a298ff682d704cc2bc887708261ee46048d810a260dba098cb9f1a3e104c6d6412d87ca08840b582d707f20e0411b8105009204c413b84bb2aea0ccc1a58293125204b2199d57506721c14086915b043e45220b5c0e302da0414024813104ee12ecaba83e507220e64145828f069605ac341812c82d7160c3aa86f10e36047c259816b0b5615ac27188d285af08dc1f8822102da0f9416b832f00060e7216bc23707e208840b683e505ae0a64001833285af041402481310442038c1f282930dd60d2c16f871a844308dc08280490262088425e8117023202e40444221aaea0f9419c82971f4a0a6c1c18f2f2b0e1bb49c4810c826355d43aa8775099a069c27a8220825b15e41d9819b0eb22a1c4488133026204b4185809305ad13d6b9182d3229113363aa97028093041402495750eaa1c9408281a7029e133427a813321b513d63aa872521b604d468144cd89ea56cc08281a7046e55d40a783b3069a141c2e480390a42133468181350f5a08d486844cd8e1a04cc26690d08a0f300c3868bd489eb041427a8049aaea034cb7f804889eb04140edc773034e55d40a783eb03b6141c681813309e9141e0d3814f026a13d686a86e3150d076e68b81db1b2d04161a281050ee655d4aef81f7aafe2a445888ac514f62c241ee95bb11424a6c7518af527ce2bfc0ae81c50196045c08c80bf27c2554c54f41058e1e56cc54f81050e1e55d427a8ac4807307dc9f08039023513d61a283e507f20e0c273870f2b662a7cabf95750e0a15f4aed8efd15d62a4453d8aff00fe10840f3815d1fee445c48b808889c7081c9f944bd846e55d4af580e309b90d16aef817c846f0f94aa28237011a4ec41c08383068a17b4ac28157019612f40be877316122c440e28a7a897b4ec41dd808d09c612f401687732b2d12f6271808d097a00943b98db8897b138c25e823727620e0c1f28381068a055c2f6808d0b3e141c3b984f5172d141e11b93b1070617b41f28381068a055c25e859f01d613d61ee8dc489c708dc9d883832b0a032c1f28381068a055c2f6948909ea071411b948927620eec1f28381068a0e0c2f69585097a055c06584e32d9e321227ec8990f2221da27acb3705762c8a271cdbd038a2e7225ec23727620e0cac280cb07ca0e041a281570bda0eec0469575097a1dcc68b84e316aa071469044e3aaea08dc9d883830bda2d4caba808d097a1dcc68b823727620e0cac280cb07ca0e041a281572912138c62181c5838a5742271d575011a12f43b98d17046e4ec41c1958501960f941c0884111224a5c44e95711a3d12f6aba80d2846f02341f295452aea4ec41c083bb076e0d0c1a2821105263cbc04d82370e56043425e84e305d20aec68b44e386be44e486981e702662a7a25ecf2f0dda046408b803514ea177469742379e5e1dcc08c8117006a29d43958d2f25da4cdc97592d90e4608dc5d98bd518363054548868709c508de11b84bd0dc6090668b81e718f908de11b82330482474a11bd215046e4722279c5dd29924502273c3e52b7d088612d827904620a24b67822089c704cc72344dd87ca3c5a26ac05903d5133663381e71a05132630881ec898f1f343de8ab8826f04cc09b8af48987130c263925f086248c2263c43b086a48aa261d241243e111c92744c18e4a053c21189a721d112fe25f84c1222a061c7f944c1831206447e644bfa23247140c28ff8895f47c48fc8437203107860f081ff07b600c20f0c3d1079a0782256c69505620b82172c13505c912a6054804480ab1ae4af890772b36015445040938b46024a253d13320ae05fc87b44a586c235ba250d11d2032061c902449faad22c8224dc4930876412a24cd13d2eb25c9c8044493892207f42288439206507f622a845303f912463cd91b708ae110491c448f978a1afc60c4489a3363fa40c3910e890b1544a78435786ae2fba23ec31705b20daa23dc4d90f8911769f3841c88b319dc90041d7829e075a217d12d225210c4893435986c20d64694435786c20d5c5f2440b89c202221a4c6b719a10abe3cc949a84af154c41141dbadfe07c4acb8d6e8147102c16282bb0541023e054802c80b30164368808f0bca373405189f90692117404740a39b9a03941f180a90eea18e4b3783f8811f1b44054877500b25bdc157842e80b301641ff845880b31b44054877b04fa0fa4072848925d64bb40ed824b052e143c99a8257062206f407b86d1017e5f6c4d8866d08fa431c928908120ae01640478021090a028a0edc47b0eba122424c80a909261b4497592f301ca1dec6e6872b03b6123c34390fb057e04cc170448988f60c442f6865d07064cd450588db0da202a43bd849124aa126424492e108161084162831e8933093c15f8a9e8913124c368877b03b6123c15f84890dca49a2247c2e916520a8223dc6d108f61ad41ff88db091e1242249c2f1057e0b2a248c6b703b7076c15f8030891f0fa4054848c88f702a4368847b07c612363ba8a0888f711ec22cc6d10d96116223dc6d101521dec23d91ae89130bc41278031065a0ecc343849507ae) (ReplayFast.packedGroup 6 0x443410e910a81c70f84055838307e6012474d8368809b4f9c0719497020a1dcc1f080ab07060fcc02680e30ce216f49f380492afe0e641cb95f50246045c01a950f05364bac0b081792ab6058c096880b271230220b1c179258230248bd8b2282c34e84a1841238ce20a3c087828b019601dc9f38741069a094c1c8957f0ca6048c6158369277207d416841238a424f9c0bc87412b8204ac26c84c3024620743418199150e1eac6d59297113a3b9c17a40e3809a4f9c024957f02f202ac1298391020a046408d828f1dfa038c5c484d90082570461540e3a7ce3bf40bc877307c257d410e87410002058407181632322461421e8fe882c71b7436b918e82c33f2c883843d220901369f380ab020a1dccabf8049009a04641478efd02c219c40a0416182f212245ad910708fe4412026c4850af64f9c024957f020a0f84055838307e609443b984e102f20da402682db1856007413780650ce219643f041418922124c0fe849b2061038e0b08954817336e4ac88d428157012408293e70e82038c3b983e12bea55fc0a093b902f20b6c05580b90ac630ac7d18118815715ec08d8fa302c61c6c239949d040202aa0a0c10501c61dcc1f095f5035e046c7d18141001602220d7c0e3020a1dcc1f095f5017206bc6158141023106be9f380492afe05e407183e12b820e045e441419f46058c2b1871b1bc25272071c14101c505b65438d8882830f847d19452824711d426c8e2c81c7046408d80e30ac60504ab9804927ce041408d81230b7a04640b6800309a2119c071856307c2173c1f883eb01ee55fc318822709b24dc45c481ae82470464071811b0ac6048c0a0803d07c218c42bd81050ee657d402495d304ae1574b9585cf07e207dc2368de109bd07de9f38671097e07dc2089333257230745ea8be5064e30220fbc241182906be5ad81af2219079e2838c1a83b74cf499f41afa20643f4703910a826f04dc61f416b8082046a0b1c03b09fd04b6217844708764492082c049015b0f841834049825a0f84afa957f00921cb40568105173a36ac6de81319ca6229c3e488dc820b012405681050253178cc014105815a041436883e1009204b409883f3067624fc12595f504a61acc339812882631b4402483e1025a57d41c183b7127e084439e85e3125e19ac094d2bd082104160d781292aea01241f0812d2bea02b40f395df020a076c0a795b3040d0416096957f00921cb40988891113a058c8568105183a394c59141639b72394c5cb4131825a04a42bc80ad035e55fca738683026236946dc8375172d04c60968129015a55fc024957507c221d485681630ee61bdc01c83830b92139c290935b02d504a6aef81af025a0f84afa957f00921cb45878a7b1622394c450929b1d462bd40948b09215a04145484129825a577c1f095f5161e55d436881f6815b577c0d7812d07c257d4024872d026202b45878b111ca6228494d8ea327ce2bd2056c13103f204b41f095f5009202b46de812929120cec6f241298da206bc09683e12bea55d4b9b8671025102b609881f9035e012439680ad1142394c27e884129ce088464240ad825a4a6c42094e70d064f9c0d78ea3015a319a098c1f92bbe04b4abf80490e5a29ec5cf813107c204b4afa957f173a2104a738b3704431a0c05641f9825a577c0d783e12bea55d49f38725029e07e443a8773040f00e49f141f99b6e1cdc58441e7840e513a0d7d575035e577c56241af825a55fcaba81af16a50416024833b025a55d41f088750ee6041401c93e70c8e08b439e85e3295906be024872d2aea04b41f095f5035e0cec0f38d1f1ca6228494d8edb01960a5c1c181631a2e210468e41e7aaea079c1258c3e83cf04b41f0957503ce21d461f41e7809206bc19d83e1052e05b406582990c8e0cc439695751db6310c36283b7286d06be09683e12bea55fc024872d2aea52248568d17035e30fc68f8d170e5a394c44f8d1c835f2d545958b57108204c6448889d25bd04b6aba80d304ee03ac01295df02fa01243968e5311421edc43b808e8223034c1af810c81b724dc114893080930124054812d005901261f095f50092036c0888db708062c3a088d575046e0d34abf83e12bea012406d8c1b034e2e746db8d1d1b7a21d43b981330b460f7401c8c830b92079c29090d1133a053c0ae93e71b55036e02483e12bea55fc11b80db07c22e746de8111076e379400686228223306c15d8c82820b0f841104049aaea04142bc83b32afe0b5c35a8111013a01245cf8b53026606bc3df889b0d6e1d645cb86830ee61bca024c111013a0f8416b86b52aea08dc08280490af20ecc0d687b50f7e4a5c44d8131053a0a6c2e58f2f0706094c7538163123a1d5c3418709299a19c416884190c4d04c60658ee72a724f9c6d6411185ae1ad4aba8237020a01242bc957f069a0ce429085330262044407183331dfa5b940fc816a822355fc088829b0b963cbca4b806502d50cceaba8237069a04142bc957f00920ce4299852102620b5c1f080e30d6e2e5c08d88752af60cca19cc36f00910b5e02482d706720dbe2bd80db090a102c08d433985ae036c08d957b268e0cca16bc0bf2aea08dc082804901b64f9c77e857b2afe00e416b833302d61dcc24286710816046424980cb1b16566c5bd433380924f9c77e9575046e0414abf852102d6)) (q (ReplayFast.packedGroup 6 0x244497f80ef018a026206bc13b00aa03dc0558b7b1b1600545758f4718c2169cae994e70d06035c95687090afa5fc41f181a1000632b49d794011b0203bcac7939d1142368c67c40d78afa5fc400a83e30c1e11ec97f93af08f102ae02a88091b1501566c5813b148e04d41888b7b01ae1dc46c48055195a0f84055804d009231846bd8d3107621a1c2ba83232cd9015609d80d70ee23624523813506222dec6c5897500aa577c57540d7948e04d41888b7b1b16041406b41358276362c6c28773026a2dec2d1815f07be34c407785a50b8a576c9ee8d7b0b0236244898aea82bf04d45bd8d8b027636143b98105195a0f6c98e8e0b14122bac6c48cf90af2017cbe88d80826b361440f813a80bf04ec2d2805f1a9e577c3a28aeb0ee61dc49f38d851b1235ec09a8a8702da1a1c630405f80be05b40af8c6082db35ec09d95b908122bac34186b1026a05b20afc2b717ed01be0cd8b7b02be2fda02fc05f03362dea02fc06f15d6017c6c5406f827608bc67c93e7130a360202fc05f1b12066c5bd813b0ece32b40378c61057e36143b686a50e31017e0cd8b7b0276017c6c081650ece060c656816f1b0a1c54630419b827615f4188957f1bce3614656876d1b163624a7b82a51142318435492891e9a02fca3e8aeb05da302c36a80ee82bf0d840af83a7243636020afcd8906c206a40cd815f15d60e9490d82c51afd06a60548321130a0eba0afc36107d6168c0cd876d15d6057c1d2887d1a6237d4396815707fa5b0c1c0837f2fd9066e0cd82c3148d066eadc82b718c1006e00d82e50499066686790cd0902420a0cad53123c5060e698831116f6000c1e78183032a06641598855057e1e0c1fb834d18c256e43018aba8333200494b97ab1b0106561f5847100060e9c368921b130a0d3416492b325ee180c50d418383061f0cbd582c517e5060e1e78b1d057e000c1d387b71b9202740c1921b18ba33ccbe192bb056632a20c1c361069a0f3c58e82bf18c2270c5e5415f9c061f420adc6e524f503be3a08001124e362a06cd6e125d21d6a02ac5790e6a0152017c02f02b6259a017c02f07b20654077870d02be2c3c1d5869b0f6a4a5c06c415f8ee606f4ab5870f19ce02746de8dff0f8e1e9c4128d8881df06541ec8d9b01de057c57a81831235065650983cf035e00ba0c1c5810995057e6cd802f07b215e476787b5252e057c5098d9d103e37fc4b3415f96523672077c02f1b3636740778af502be2ca4509415f9b3603bc57a85791b3a00bc1ec881f06ea259a077c3d901de284c3b9870f251232d41538c6681df00bc6ce83d90afa0f441ae898506aa1e0c4b38d33100a169c9dd83e70a263be429081cd0daa055c06181b5032903666ff8dbc805f00bc68e83d901de1dcc0af89670306560cab585810e1e25b4b8b803d2bb6322c07a93c5123603648464183958a0f6401780ef0ee6066c681415f81de00bc0adc81f07b103be0cc83d9142603bcabf8c8b03062b14adc815a81df284c68e8d030aea0f644b381a9158a066468f80ef2b7230fc1528c8a81df56e461f8d1d074e1f4466e83e52b7202f45058f3307061a0cb8388912e3500be68b802f1a3e03bc510815f1012259a077c02f2bbe00bc0af89671a2e340c68e8ac50766053c09a90d50d361ed43df889d113603bc68f415f9a2e00545628d1d0766340c34d87b5113a347c0af891b2c465b6466e415f82be379c1ec419b829e5c7a0afcd1d1a3e345c681852509560ca466e83d90eee0f7c0cd8967002a5fc40af8ac502ae28841d98f472ff630fc1a692dc8337347468b8d030a4a05740ce859b095657440e288a1114637ac3c682708307066c0c141a9835206660cc8a208353284c1e78d0325ca39343da834d0e86066c0c196e71a3d066e0cd8715005d066e5098c8b079a340c74a8e4c8333284c16181e68307322c509815b854a30fa017ca131a2e0b140f3400d801a00ba0a3c1831be9048e06780ea812b12a40164023805a008c254408f8316034a011c02d02b6023c0f88023012a051c16182b10332048c135419983160a22091c3cb0d4e0f140cc81e5024608c20ccc3cb0d4e238c13a8219013a09120a3c6a7078a062c1968309049e0b840cd83ab02660b544b081ff07a6048c0f2827304ea091c04e81a90f6a1fdc3a5803082470b541a983ab0a8a5b6c11540958316066404a82d5028e0a8412783a90336027c09981230061008e01181b1828e010a04ac2e1057a0ba2011c58d1c0a1c240e580950362008c8de41b1831612b204ac2e70b1a381405491bd25ea060404a80232e1a5c5426d81b083970c24186838b237a062c095830b120a4b143c14095830258b42d480951dbe072a0ccc32d057a0b3a0b1c5a91d4903862d480e12aa1056e016959d03e1023e0f8808f2b3a00b2096c15b025d023e047812d025e06640ad81bd03e203541c7837906ce4fb4069816328d205f20b1c1a70266255a096c1bd025a023c0b1832d06fa0e2c0c58337035f1e0c400929729e9058e02180450316058c069419985e20f5416e8163874205862d088bc825b07c43b7802c82470f5c115874b04b206a2071d4f70141013602483e1009a092ca44800306d2504434c8c2b06a102aea44804906d202fc638404d820a1dcc1f095f52afe0124055825327ce05e4071804d16b6441c6c286e30dca) (q (ReplayFast.packedGroup 6 0x355c1618c0281230bf41939751065201b407b816d13ee05bc1b581930122025c076432986d60c9c0f9c16f065105b60b7832703e60d943549751065201b40b641f3864e5d440b7836b03e651c4aa3832883e705bc193836b03e619bc3218329a2be45841378fda864f03dc04542fd85fa30541618d6e85fb0b2417e43258faa0b0c1568ca0864740ac1299038864348ac920825f208d0c468c682bb22dd0c1e7f283071fbd0c3e81b825320890c3607b87a885a70f64169430784d63f82180c25321290b3615382cc832f03dc56d819685fb0b1c5f742f588e2233c04642f18b4a4d22176c05b064a2222172c00708390b86135917e859745cc165919685bb525c3ec811885b7193c16d91fb09f2484216dc4ef08b10b5e39290da83d33a0ca5981e926290b4e3928fea859f08dc80d42cd835a45f2054c0a909aa008a15fcda5057e3022162c2c514b90ace166828f0566462a166d171035e45ba165c23723190b1615f89ec840326dc15589b8832f0b1410089e3032e281a100c201056a2eea162cbed04022972094c129295901562268054857f196c02a42bb889e0152159c44b00a901f603e8054854f125c02a429f892a015214ec44900a90a3e22380548503114c02a42798a52015213bc44300a909ce220805484e310fc02a426f887a0152135c43b00a9098e21c805484bf10dc02a4259886a015212bc43300a9094e2188054849f115c02a424d88aa01520d7c45100a906ae99e81ae828b05140d541bf837e5ca2123c0270759065e15681968177161c05d424587020bf2120c10f1e8507169ee80a8828305040e242258c2e4e3a0c7c2250151051e2d18579031e051c5d4414b8022052a11bc44500a907ae18581eb163a0c3a116c3ef06e60aac13c418983121282115c8cf08e24c4425141638efa1de4368816281a705f407580250b4604bc74680d2844309843058281059a1fa43f3886b0d9a174a03dc07b00a908661fc83e101e1069e0d3829e840f1bc42088a5c830f44849078187203901ce32880730b4a4c92100c2c3058e0ab464f417780c6564c44a817683fb30ac14d41db8016004404441cb83b6072a0fcd61f267d064669e8415069106260c4819118bd015e02b805483ef194432280c482bf057c02a41f58cce05748aa41e5894a30520edc6e5167507468af9093090245820e5cf032319062681e81891f9d071605480d4836b18749c741afa8da518c14b41ad884201520d4c2c1058e09e20cdc10d057203f2073c2b905950146ace805101d600b4012810d2dca0ab40504051ab3a023c02880a1005a21dc3da889d29ee0092029c24b0d46014c073850e80a31aa4028418387d24cf40ed8efd0632573a0b6d485060104163b9810481df205452a409780aa025c077857d1c120daa093c12720ea098483c412784be098c8e640ef81ca011404b818b06d1025e04b80ef0afa38240b740ef871e5aac074c12f06a6034a04bc09701ca022a04bc0ef01d21b44093809702be551c9a081830de9025e011875501ca0114baf80e707d205b4a4480410f5e025a093c5a70afa049c2e3416d81ce03941f4804500465d7c3aa80412c1e1ebc00a8096824f03bc07486d101ca060c9a0815f024e0114011975f0eaa1de400a94892c1d049e07780e903064d040af86ef0dda000c07383e90342169c2be93bb0eda0734a28819b07060a644a481a902da2234a18812706ed06a62be85a707d2248c4cf82750f5e119448c419b81de060c074934102be15f49dd94510eda169c3778003036e05b449196e882db057c072816d09461d04b07975f102a22aa0b6c3e9039a03940d0896f0a060104baf816c830703a41f493a72a8e1f2c0ed86f10b520e0c35281cd07e6602cae9877882c71d540114097812e3cea077c16301ca03bc421959d09463bf404b87410a761084200924881df0fa4077888f071d03be07283e901de223c02240ef81ca0fa40778367111e0352077c16301ca0fa407785a703a25bec07f40ef82c61b44011875501dd05be1ac835682bf057c257416d883654c4234950d1401057eb019015087a47ba0a0c3c1270901fe03f80548277050402a4135816e1072072c0e5023209dc2f286791b9903be3bc8395012e486206bd831216203165c4805481570b4c086409989024612037c6e12351017e35486f680ab02645238d8b00aa353c02f806e813301546a780d700aa353c0558aeb074a362c09d809916f60ac465680ef18c256943548d890af203146ff809d0f864a5ca7e8801128e33e2077c055057a353a04cc0551a9e026402a8d4f01562bac07782b1195903be09d95a51b1201546a78d8b12462ca467c40d785923612055c0551a9e4a2404cc2bd18c1015609d8055013236140558aeb080632b4153928918c102ae09d80991b0a035c6308f0d015636241d985790ee60154062809d0cfa15f435486f708ee1bcc31f8b1681af02ac6c483b30af204ec04c8d8500aa027c40f80c59b162dec0d6941d1bfd02ae04c959d1b09026609d8055013236243b889d50582318204ccd8b00061d5402a80f7027602ac5bd81a10b4e0f8c00a97f115d63d1c630857d2ba60264448889d018a32b49d7958f2802128a062c13b2fe206840018d8b12225b646984099827602ac5bd85a700aa005457595d30afa3d1c63097f10342000ca73868301ae) (ReplayFast.packedGroup 6 0x62c1c7813321a6052c07b807b1b85039e1c7953281a3057488040cd8746006c1cf40a5819a03ac06880f7014a006c00a808f05ce039c3ba40cd819a047c07b80a50eea062c0f882c712720a12066c1bd03e203dc13e80cd0d960ffc07940e782fa03a4047408d8772039c3aa80f707f20f7c04680a50da2008a046d2f501ce5774233801507720fe41f083df079202347c9858d0ec246f430d80fb0d4a03ba07dc0e70b9103be365834d025603dc0cf852129ba50fc380858f0b4a253407781f5133a199a077c80b2269039e07b80e70ee21ac40f740e78ee21dbc08f40c9824228040648a5c81ab0a0411b8ff5043e4012060c2a1037502d62d18e8c816340ec92182a1049a49440b5976e810b1d04077406380c60212055c15d0381027e1258983052d006e05a8045015607c40d480b5008a02ac05880b5008a02ac13d809f003605cc12580a081630ad40f840ab816a02c400a817d008a014405a819b0089027e05a80d5016200540be80450d0603ec09c959d022202ac06080e70af20eac43b96d30f760dec07e87e3013e099a09cc0b501f6076208fc1a903e103ee05a80b1002a05f4022805111da0292058c0b1016b588c07d8025003602d41c7817d01ca047c0508043074a1afc262411f82fa0c7c10183a5027103ee02c81f12aea0394050810d132a0a8c07e401b8036047c0f8805901a2011200dc11f03e2016406a8015029e006cb11870701f5047e0ac8097028a1d54b11811e82b30514aba96230eaa1de4383882e828b056407b814507ce05b20acc045031e00b20a2c0d5028a0e3c00d814f06da434a0a2c1590d4a07ba08fc3d90a6e1c1c0f240ef81de000204bc0970187030c94482268187005404b80b1809e011204bc1e32512162c00a809705fe559c0db80b10c5627da04bc1e30672169c2c5837f07060e1c0e79647039a047c061837710b65c340b486a108ca06ac06280970ce1047e1df949f06fe169c0e6811f028a0f1c0e7838303c60ce4944858b002a218c10e962306ca05bc17441e3817a282c0f193ad02360dfc77c80370c41089e072822d066d05169a784d30289087623a847308be08749d7822701890ce619c8063128658dc44643398b4e526c0e6806106fe591219bc015008504ce099817c810b15ec04289f90a6625ea199c57d28f90cc62358780865b1bc420881f08147028c0f84055a3e2481402a901884bf097c8b742d585aa410a0ddc1bb24590ca60f880fd0d0e00b2176c63b0df60bb216ac2d5244d065e28284268167065c51c80b314210c9e2ef8f0084bf3f8412f917c86233f74137916c845f0a747f341b38366577c6b041b3abfa36ac0d98d8f1b5a388c11741b3abfa3a6c2748dab06222e2c42a8801036624d2188c5811d4231bc07282a5197d0c3e241847f212d0bf62d094e70f824db2179c47d06d90b2e16b9021241a09bc1269203285a485a12cc25905963f741478fe48597093416542eb85e60bac14e828f20390bce8f890190576481a174cfdb05d24582175d015049a47d2174c29d22b90b5e81091f7053a4832117c22f1a150b5612f829d24790b2e8b9829d06210af6acc948b2aca4b6a150c2a104a609bc81642a1a0760a74910425d84ba48fc822825f24510a26b5283152eae19ba136c60b0c224892019d13d2f8200cc811425d84ba4874137902884bb0a74187425b84ee3f8212cc3111fc1091e938824d24b1051e1e883a5028d091615982ca83930724122917304a64602122c28f04d645b211cd16522ba3c2483541ff845a07fc15082a304b904ce099808e8463481c8f8825923f107be02295dd251207bc3b7805283df4a240ecc1f103520112074c0e9026604bc16a81d903de00920ecc3ab0f6a1fbc0ec82f30a3a03f20f7c1f1113a5b620f2c7250036053c87941c9a2fa45bc12c918c8377412412f924281b7478406d415b8dc6056a0d9c09b275a1d4c17541b186fe510a0c1c47f090242e2073c6d100460d8c12d805101cd05b6705802c82a306ccb97815081bf0dc4156826c81830a2415c82e8815f033cacd409182161b8c123405383de2fbc15c8c54809f05b416182b918aa05b416180af01be12ec19280910342030402783272b4a014c57192bb029e2ae4263870d2b4a12ec16b404f82da0b1c16180af064a06c40dd81c91ae215fc02783c503050726ad28d7483771aa40d8816d058e0b0c3588d7083630c9406f81a1012239243df889b03624aecada92228363037c0b682c32dfe33b20c1c2450ec905b65f782bd17660b2405783250342024407b80c102da0b6495d8691009e014c04e8c17151e07940e481ba82db02bc19280c10592037c25d80f710c205b45478d170aee0d745d481ba82db2f54ad28c1b1c463072057c0f701aa06c406f84bb064a024409f816d04ba0b240f880af04620db4202416d8586010a06fc2390586010c0b6832501be092c2d382390122060c17e81711e210bf607b807908e2024419282fd0496060c07b832885fb068400192ba80a70f9c1c3875100a5037e06f823997de0af45d9832d04720bf4ad28c1a84730cb419281b10472097412d824b05921ca40f8432d97de1d5407b832d01aa10aa196c2bd064a024417e83e7034230745d9824b01822a445948bd525760ef4853805380a6488a194c08b06da3a540d69016864f2a141638ade82db)))) (q (q (ReplayFast.packedGroup 6 0x10c01c818b0336525c021803c81df0db4357836a8087010c0ce92d88087062c33880ef033621e40b1818b008600eca87867101de0a6c0cf810d033605148578cbe828b051414d81472fee064c6b040ef821e023437780ee833f024c046419d8dda02320cdc0b50089064e65f82a518dd063e0c781932076098c8244193850209cc921418fa4b24144137924a828f09e40a3418d834612cca18418b811a01240c5813b031a1bb40c7819322fe09bc8c54193a07a413c23f9030831f063c024818b1fc209cc8be418f8092062c14082631fbd0636024818b0ce204ea021c0430489051e57f8d61028e2e2a021c05d0085062e02c80b505b9027e99a809e830345dc8b6848b212905f6883910504a6440a0bbc0d302eb05d416e9195231206b46d68dcb171505d604a808d00de028429c407780ee359412684a682e7468c8c7826b230505b6259853882d745848b2828f22b903360d080cd039a01b43ec83e928e654ba0a3c09b1b5a051c6d5416384f20a1c13c81ad246d058643c8e110231056e28d8641016a145a06ad5ff01aa5d9208ec617023905664d68a6482ab0a7c1538a5c82a301240d292d080ab01540a8829d059d054680a828123e5052e8ed82292059010e021917122fe094c8c5400d866600320a4d3130019018e031800c828b06cc006413f83d2003209cc2f1001904ce2a6800c80e701cc0064105820a0032097c2f9001904b60bb800c825752cc006404d809a0032091cdf700190486aed800c823f0abc006411d88ba0032088c485001904366df800c81fb3c4c00640fb903e003207bc403001903ce36a800c81df38b400640eb8e8a0032074d29d0019039ebf8800c81cb09fc00640e39086003206fc5c100190376ad2800c81a7171400640cda9360032063d0ad0019030e9dd800c81774c5400640b58b4a0032057c5bd0019028e299800c814315ec006409b8eda003204ac5a70019024e3b9800c811f1dc4006408d8b920032037c5c7001901662e1800c80a316fc006404b8afe0032024c57d00190116ae9800c8087010c8be825722dd010e131823722d900e601c917d035e460201cc26304e2463201bc15b1abe4982018c643266a0c6414d402d838e5722014c00d0afa18fc0c64025a0060032011c47102f21d0416d401b849656dc96a400d801a00dc024802d004612a4b81400d80720144016801b006e011400683090062010c0cf83c30096092c1f28de50f2e243c108869c801b012c066803900a20034016801b006e12a40228025005202ec0f5402580a20e9c0128039001a00b499d813f11f5003600680498046103c086400d806e011404d8049005a00dc022824b00720f94273952d0019012601b808c805b01bc01b804500b20124049817d011e006c254802d01d60bf40974093806e12a40118059115e01ba047c023006e12a4194408d87c212a4011848c80df028407e8023055207c2021c17d0af20ecc046802303e2010c8d4806f0db6230a046c0230ce1016601180a28087008c01b842d008900a600d80588047009400d80eb00861b440118029011a006c069408d808600e401b95df008900a60218039006e01141a2819d00861b4401183b30af2023407e809511421f0c04795ef2a725ad471586b5019602bc3418a87123a539c08e80291122226404987911c9102be01b804505c60cb204ac5790f6e4a6c27d408f8f8654e498f801b069d023602186d1004600e41da8037008a006cb7295a1017e2cba021c01b006e010c0758045009202843b380248087010c012801b01d60fac1c785a307d601441d3803709521de41e8804507da41ec40086b5252e1bcca9c8683019605d4759817c80bb190c780405986162ee45c14051806e025201cc0370952006c02180eb005a04bc1d38160803700e401b804500b207c400d808f00ba014436083e31412060437787f902d21c6a02ec05d011a00dc022801b03021fe438181690a1a1e64054c06b0391017600d838f02c60172052c06b2edd023e29e808d806e011400d80510d8206043fc870302d2037400e806b011a0acc2979197231645c49a0825322fd023601b804500a2006c01c81810e06037436087f902d20074035801502fa06f405480e50292139438492ad11222274071802480d700ec0b5405180a2006c1b5405d818605f401b804501ca078402c81f1003606f405486f70d0605d40214051807252f401b84a901cd00f68c582e1232d00e601b804501ca00e401e804b814204341558042807b006c1f1836925b900e601b804501ca07fc01b80450072006c07286c1042a04441b48e15021900de01b818b007a006c0cd83b717c6060201ec0a5007a05f401b819b00a200f4047817d014a1b44011802501d602d4097403d8096028401b80150096048c07b80f100ba031ca50803d21220ab414180ae80bb00dc00a804b01ee03c403d961301bd012e01b801501ee09f40c580e9272a5ca40a893b700960184036806b00d203bc18d803700f602341698fdf1fb23f2c7f085870c7a52a410687df103601747f184d904a63f72077c03700f60054075812d1f9503a601b870f03160ee49d8819f01d2077c1b440e9814a00dc387818b077203dc01e9751018e528414d86b50dda39d4057c0af049100f60d3803781ee0554944818b06da04cc1c790d301d200f401b819281d3) (q (ReplayFast.packedGroup 6 0x8ec00280e920165664ab280bf0455004699a94b72572036c3249547103200442f086251baa126409f810314ba02dc049836b06da1b3c95d8a01056e28e2008d485000e0044a4580b5266a52dc06d841d003a04949a44145a96e001429c95311baa54ba0a1d1dd04520a520a0d00b035e090c14a413f89324034372840c827b101c52e40a78346029c2b1813c81b3345c60b8a8f01b2300209ad80b010d04b65918c15119227b2094c5e32d5d04660248279023202d402c411980720bd208bc4b5096214e2083c0b51df9040625b816c81e714e401c40ed890642d2072c47f091642da06bc1e710c24214877848121d901c6039932500e20d2a063cfd10202422205fc281028e06bc2788fd28157559409d40a18fea050420b4087810e0282054c18b04bd028e316865f2732016a043c08704de09348c040a1a2fa096c8c64081a05a0934919401d88be11841688425003900f601e808128ea02142868306807b01fc01e80be801b5ca49db80ed2b920032042c0050a7100f60409475000a046c020841d0bc612e40428119000601a47179431015e010409a803c810b1434bd285df034d0206c0581c8802700141cd836a800b004c0628013011600147ee80a31fc2062c14797cb1fc9001600980a30a42133c00280af119e000c04080930836054406280a1010a03cc53189ed13b228e41b080aa8143004c00280af000603140458dd111ee5d7a040c0130102028403d82c48143004c338815523190206009867101163f9400280af0026000c04582c5014637447f088f704d603e43ec8fde800b0014051801309ae028403780950102031c1a680e50946022c2908419015219bc31f86f308da5d7c4f6807f13b202ac53140a98146004c040808b0dee1bd4236948b2ebe0c1c03f89ec810f3f941358fde8103022c02f807b054e3f8202fc2c50ce2022c4f6807f1fc90016009800506da3a5404582ca800b004c0458005006f0dac0b782ca800b02a4051801309b2135c04582d901ae0c4c18b80871d06017c021946d006e1a0c2368269000a05ec7dc8eff0fb202040ee89de806f05ec01b8c1480bf017c74140d78026022c1bf81070087045c02180d704de415a08bd261248609dc8244107814651b474295650d5d035e1358042818b01fc05fc07b13d902a633886170cde18fc009808b2fee02a40a18e95059502a630b866f0c7e19c4bfb8e830026135c32284d906da3ed4bae829913ed00ce1b5816f02c208c2009c0a3035200cc0b18117017e000c00988f70326045c08c803503b604b408f808900ca05dc0e4935f053605f4459810702ba309c64d82b7178101868a6915104a6453a009c033022e046401a81db014604b408f808900ca02fc0d4817707260e341c283970ad2001414b813f0d0634bca9f97af09ae004c18b82f3012619c43658ed50822067468b819905de3ac2019c033034615a4002833f0d065ebc38d806902cd00ce00181a9006619c403080a90cc901860b1810f11ee0312019c129035205dc019810f00c2199438e806b0dde0722019c00302c6046c47b81a9023602fc06b8163038a1b440bb80a3018a1bbc9af8032825306a40bb800302c6028c050800b03b612cc332856b017e035c0c68467018a19c49af86d1038a00ce094814503160084062913d00660b540ea826d04c218cc385943d0df21bec438825d0f121854a8887228353028c16e41a58232045c0339560833b0afc0ae8486832705dc04986710391062e0ce831082c30dac0b781928027058c0b0841b09b2133c26b80030cca60c4a1880bf062a001474a8e791e823bac00982ef04c230d20b0c41b02c6133c756804d000650c40a88af302361b04044401387d60db405181610026062c03582dd03270694129828f23f9062e051818b01120b7403081d0831705dc057800305d6046c2678ebb2861005e004800f002e0224725416187d60db48b04013800619c40b080a500d653a430b84cf02ee004c33780af0dde4d7c32294e906b60fac1b6818b2a1a50c476c82611dd5062e1f5836d176644dc15581db03fa30b20b0c3eb06da0d6c0b0945722ba094c8af416183260584051818a834f01ac20e41a5a3ea09ac8f741a18096026c544419f847e08cc7fa419d853a094c7ef41938326094c14e90168327405413791ee83170464a8e80a50316094c188418b814a0c4414e8fde804300847f3826f231d00860109182824f09d40938a00805700840159035208209ac829402b80560934137924c8057496c13b923a80430084117918e804300ac0ce8193266a45d40cf91e904524cd48f48ed90342602c74291312356016c3ed9345031602d428080a302fe50c4a9890f520fe474ca0c80210bfa177c0f6933f05ce25b20c5c1a1301644c40c584d902fe43d20d0d26f0502496a0cfd42d22e906767cd8f570c2e13da0c9c02b204a50b4829402b83264094015904d035e4102015c19d014654c47fe86050a1a3f5428591ab0a0202d42758df30caa3b64a188fb7266a00ac807822300b61f6c9a281ed05ce0bb482d940d03f1067682087d91f8e522c2419058832709348c7418b8852109c2ef82e482c702bc0bb4147835e0a0482a414586420c8c14e826f243d02c605a80ea807b19c49758177016200f4824827724c1010e928824d207500f6135847f24f900e60c5819b292e) (ReplayFast.packedGroup 6 0x5bc0af84c1275254c4144402b8026022c02c801f010a05c401b402180560214010402b825e004cba985d713ee1aa494480dd0b42008400280f10056426484e81c30f86005c1868fbb02b2024484a953100fe1fb44db4021808a004c016808d012600844fb97530dde026c603943b251202dc04e830d02b228e410085790ba100b6009808d01e2008437686ef008a301c05b942d061a006418789ed047e3fa2010c013011a024c01086a913ed00ae009882c804302343788093280600440098bef13da0ac45e340178116004e0098671005600b401980210dda00d408780190076005cbb34035802619c401086ef005611d2019c02d005602a2016c05d002700e40168021007a001401580490392069403386bd021e551c0449453267e527c99a81cb0012177c2f4938908ea1a0c009809301fa00cc06c40138056072499f8629034a00e401e8085000a004c07a81d7042605bc1b5816a802700ac0e481a52a8e072c01c80852c46004c0b7823922c100ce04980fd01ce06fc359402d84b200ae02580390066133c29c80490ac2000c0358565005a192c19880650202045c2fc811f002200ac01a86f1082207f45908c19093e123cacd4035806601ac01c84cf000601242b2802d0c9602f4bc9804b081209049d086250bc2177c08b801127ea03ac02192eb0d9e071404980bf062a035a019c0390006012c024806b0056011c29c803301aa1994232943106620e341cb8fa2806700ac001804900860bdc019803502e500ce01580030092010c17b80472a6210240198173286239a463e404b808600ac0434049807202d40b180f2808700e40d48327034d00ae02380a4804f009c8fc80e52411009e0c180ed23fd007e00f8021816205d200fc08b00b2444c01086550086007c0159049051e40b432a8043004e14e4a9884eb0a16418c99a933f0412404ca0682ed20c100ae88982bb049a48b4742926d0056157c935402b849a0aec91680272a6244f411e853909d64cd417691de804f034c213401f8042195402c91130bbe007c15d824d245a506403b401f8caa010c32686510c9217ac00190491c02417c8099063051e1b64816802720c2180400f80a2804f177c2f584d72c3e1c8429c804b0292118ca9740218042415c013802120ae4124015942b054100ae02c804900c1009e824863f0c86417c23f903a804301640109261004e51446b2402780b20304742926d2f96034c99a91df268248b4013911300fe06146b2805b05ae25b43ed952905ce4d14264913c8043444c015804d054e030433886d10c860a7499a93412f960c648ed80d32176120c91a86e90042052c0bf822121d6472cb5c896d2a520efc17d814c80c3065c037404da2260164a2881d280570a740408059222600aca32807680573e9c0218003016a034c2858501286254c493f84692102475499a804d005501660c7805900c201f4930828120ad01f612781af209101860c78059048e414202cd7cb016a037a026d1eb0c160994105403f8a1a033201dd0990602425a01ac6e10dc64632019cec51daa09ac7644029805206b44b44029808e03ca00bc41f03921bb40c082530031004600f804900b2004400b801f011a00e405a88cf035a03147ef401f803e005c0088086803f19c4042812f002e004400f935f0c7e50ac060401f8ce200a4a1586410c8a0014bb7800700125144bc08085016a028401980170022029c06d91372bfe0dac1b682f3054e5d747da8b5d053212e40b8801f08d204541028481024d00a63388085016a00cc00b8011006a07dc18e8021042e00a41b5833b282a147a01ad5ff006a09bc14e822923b100d601a8ff7043e401a01ac47f04a6409a014c15f0052067c119913d04a63fda019c6710066005c0248021010a1bbc09040338d06005c00886710c3200140429531295a19bc05a84750256085c31f803f2162118428f832b1e9a4b340c58018805308d411f913d0122470a00bc08b002e004402480c30052076c338803d023e00ec0e440298092005c0618095002203ec0ed80852c4603840448563007611d403e8032802f005c042804c802f012405a8059017602dc05a802900220124002808b0ce23d34aae806f002e4d7c57980351356543c00c818100c2094c10f913a81ab06d438f938e8177066c0028011039254c4a5a80652711013601c808a8053022c02680bb007600a433280bf306213ca05fc03b03b600e404486652a1e30ac002940d017a06c4b2e953105e5013604580bb009a041401d841d01124bac71940bb80220724014c029016f08940458047800a00e2014c047005202dc14d846f0c8a0f940dc40b7809226ac23a80bb0ab601f603786ef0ce1011e0248613180e11d44d5956100ca0a6c9af806e80530d04014401d85360f9414c839104a24b341824011a66a004400e86bd1069007634480118c8619bc30c801100ba4d04321952528ae5f2c99a80d52bfe001433793f31d0a19c43098e3503420a9c4d3812f226e0dac077820f1c3a27da008d42d296e4cd402480110072036c0a2846502350046a5b933501b6004434184630c3a054c00e804729d207eca9888f90d3a001409c864d20160504ab284a3017e050a00ed335296e036c024900d028a050403f8ffa802352dc99a80110de21044103807d052a04f499a94b72572012402395311482))) (q (ReplayFast.packedGroup 5 0x2543658191105a422a00dc013001a001405a80d108e100660098005016a025407893952e52095400c801f05220a4c1458511000600743f295030036032200fc0130032001405a809504aa0d1c001801d8196003c00680b51db6566c35b80b880331cb4065800f1db6003200bc0af2145003e001801314c635dc1648db8801b004c04a8b7113b20b240018b96801302544ec4007802602540964005802e001400380af003d001e0048007000a004c09d8073016a11c404a87d904f2000484d882d057a202c40a80c72255002600380b52b3204ea003c0030ce1001604a80b502f20cd4197833d000a00240428006801302d43218070800f004c0028095016a0954046935f0011001605a81350155000e0018007012619fc0038093000a02b40014005800e024c1fa800f001a001c002800301ee2182006c00701260fd4006800f000a000c07b82b9026d003e003809307ea0034002959d0e4a000c07b814f005e004c00380fb21de040c08590852d0a3f22006c013000a001cace87252e6e000c07b814f1402108c4d38a210bee4392002c00701260014046400b80265b34409400980320c3c04c909e800f004c003808b0006002409d8107008900260098007011a044404580030dda00c402b942b0c821914012810d0026000c00e8020800f004c0458003010a001c004802b0152021cb94942b0d863c1a004c013000e0214045962306d607ca003c085016a000c2868dcf002600a4042850d1d0a4cd400480050116000c005800f000e5e8c036802701f213744f6816f257250b4174400b80264d04472800d04b100260118009290a4d04a3840098026008c042808b005602a4004800b26960104a894023802602140458007004600ae043811d0151008e0098007001e000c042808b013e4cd4286806d0712009c01180ff1fb6452c11489ec8043004c010402980060c0c00980531402181c51c4027810a000c1b5836d14ea01d4107402380060d349e6816e80430dac0b780228007008407d83250026008404b80950116000c015809b005a009c002808500a20734b11803f07120dfc1b5816f02be06542604027802600b40458033004e11c40148279018a5f2c81840278026022c010803529f20dac0b7802700a900d6009808b0042595401a803702de056ca168054806f0d1c3b5873b1d2a50ac02a40358026022c1b5836d07ce1abc39d942b0632015a019c02d004200ccb11801301160dac0b7818703120464126901a8067004c045813b08e209e4062903d29161f6482784831f8500b6010802d0219009e376942d004d00b6009809b0116025c00280850a1a00f4b11816906d6) (q (ReplayFast.packedGroup 4 0x33c03d93071b7202740aa8902800b003c000c001009e0022000c01302460004b1184a307c60032000c0e7000a000400180090026018c0aa807b1fc1001609180e301ce01a400a8007002600442f580050436020a003ca91000e306c60e8be518060ecc794400f8012004c163828c8017002400582c3000d003600487cb0599002e16480098006004c02f400780063052002c003025100060098005000e0f7c05a800108b5001e0098007016a000452a84a3000a204405c82c1026631ba003c013016a25a4000c0030026000452e800d000e05744c6400780260024000c095000e057400080af172e12748ca4001816a002c00092bd000e05740068095172e127471c400b800e057404a84f1231612745cb4007802602d404a800704aa5d4405a80950015001e00391071f96004c04a81090206419cb4b9086800f01e4003400d801a000c6dc400d8026298c1638c1c800b000c0098005001e003405a847102ca28bc4048d42800b004c007800d016a11c40988013000a02d404a872d002e01cc1a383fb05be0d0c1f280b2802f005c00d8157001e003483b8013001a033c9c640178032005c84b8013003202d423884ed2135005e00c80168037004c05a84710e5a006400280950036007c3658191105a007427c90be803f540c74a401d8026) (ReplayFast.packedGroup 2 0x280030016001c0008d6f16122e5c0068db71b7200240018dff0ece1f0c66587b72dca3d2c63e400d8026000c0048001172e033c0058d6f011e0eec10c90a2800f002400382c90012000c00392890225001e0048003002600040028d6f172e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37278 : (runProg 6 (evenMask 217) (s37278,get4 s37278 0) p37278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h60 h64 h76 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z6805 u64 64),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4810 u60 60) u124 124),Z7703,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5399 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3850,(R Z7026 u64 64),Z164⟩,⟨(R u24 Z1154 24),(R Z5073 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1984 39),(R Z5505 u127 127),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2731,Z6200,Z2731,Z2731⟩⟩,⟨⟨Z360,Z4211,(R (R Z7296 u16 16) u80 80),Z360⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨Z2217,Z5634,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6388,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4663 u60 60) u124 124),(R (R Z7455 u16 16) u80 80),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5294,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R Z6612 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z6838 u64 64),(R u1 Z36 1)⟩,⟨Z991,(R (R Z4835 u60 60) u124 124),(R Z7740 u64 64),Z991⟩,⟨(R u39 Z1770 39),Z5420,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),(R Z6070 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3882,(R (R Z7080 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1200,Z5100,Z1200,Z1200⟩,⟨Z2048,(R (R Z5539 u60 60) u124 124),Z2048,Z2048⟩,⟨(R u102 Z2772 102),Z6254,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4274 u84 84) u100 100),Z7347,(R u65 Z440 65)⟩,⟨Z1370,(R Z5204 u84 84),Z1370,Z1370⟩,⟨Z2242,(R Z5652 u127 127),Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z6432,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4715,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5312 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5853,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3373,Z6662,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z6858 u104 104),(R u65 Z68 65)⟩,⟨(R u24 Z1007 24),(R Z4862 u100 100),(R Z7774 u104 104),(R u24 Z1007 24)⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4007,(R Z7145 u104 104),Z290⟩,⟨(R u24 Z1217 24),Z5122,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨Z2817,(R (R Z6310 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z495,Z4402,(R (R Z7405 u16 16) u80 80),Z495⟩,⟨Z1407,Z5231,Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z5701 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6522,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4758 u100 100),(R Z7500 u64 64),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5334 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z5954,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3460,Z6737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R Z6882 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),(R (R Z4901 u60 60) u124 124),(R (R Z7807 u64 64) u104 104),(R u24 Z1108 24)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2651,Z6152,Z2651,Z2651⟩⟩,⟨⟨Z331,Z4136,Z7206,Z331⟩,⟨(R u93 Z1293 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R Z5597 u127 127),Z2184,Z2184⟩,⟨(R u24 Z2853 24),(R (R Z6344 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z522 12),Z4487,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u12 Z522 12)⟩,⟨(R u12 Z1430 12),Z5254,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2322 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R Z6570 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4787 u84 84),Z7612,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z5990,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z6810 u104 104),(R u65 Z20 65)⟩,⟨Z959,(R Z4816 u100 100),(R Z7708 u104 104),Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6038,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3857,Z7061,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1174,(R Z5081 u84 84),Z1174,Z1174⟩,⟨(R u39 Z1993 39),Z5516,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2752,Z6216,Z2752,Z2752⟩⟩,⟨⟨(R u24 Z369 24),Z4231,(R (R Z7300 u16 16) u80 80),(R u24 Z369 24)⟩,⟨Z1348,(R (R Z5187 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2222,Z5639,Z2222,Z2222⟩,⟨Z2946,(R Z6398 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z575 12),Z4668,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R (R Z5786 u60 60) u100 100) u124 124),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3328,(R Z6622 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z6845,(R u1 Z40 1)⟩,⟨(R u24 Z995 24),Z4842,(R Z7745 u104 104),(R u24 Z995 24)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5426,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2575,Z6078,Z2575,Z2575⟩⟩,⟨⟨Z275,Z3886,Z7086,Z275⟩,⟨(R u24 Z1205 24),(R Z5105 u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,(R Z5545 u100 100),Z2083,Z2083⟩,⟨(R u102 Z2776 102),Z6266,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z455,Z4318,Z7364,Z455⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨(R u12 Z2251 12),(R (R Z5660 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2997,Z6440,Z2997,Z2997⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4724 u60 60) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z5859 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3399,Z6676,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R (R Z6862 u64 64) u104 104),Z87⟩,⟨(R u29 Z1044 29),(R Z4866 u100 100),Z7780,(R u29 Z1044 29)⟩,⟨Z1831,(R (R Z5451 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6118,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z4034,(R Z7169 u64 64),Z294⟩,⟨(R u24 Z1221 24),(R Z5126 u127 127),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2159,(R Z5580 u127 127),Z2159,Z2159⟩,⟨(R Z2836 u103 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z505,Z4414,(R (R (R Z7410 u16 16) u64 64) u80 80),Z505⟩,⟨Z1411,(R Z5237 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6536,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z771 u80 80),Z4766,Z7517,(R Z771 u80 80)⟩,⟨Z1553,(R Z5340 u84 84),Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),Z5962,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3465,Z6761,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R (R Z6932 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1128,Z5058,(R (R Z7814 u64 64) u104 104),Z1128⟩,⟨(R u102 Z1967 102),Z5492,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6164,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z343,Z4162,Z7245,Z343⟩,⟨Z1321,(R Z5153 u100 100),Z1321,Z1321⟩,⟨Z2188,Z5603,Z2188,Z2188⟩,⟨Z2867,Z6352,Z2867,Z2867⟩⟩,⟨⟨Z551,Z4527,(R (R Z7442 u16 16) u80 80),Z551⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5258 u100 100),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3234 u64 64),Z6578,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z904,(R Z4794 u84 84),Z7618,Z904⟩,⟨(R u93 Z1593 93),(R Z5366 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z5998 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R Z6789 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z6815,(R u65 Z25 65)⟩,⟨Z980,(R (R Z4823 u60 60) u124 124),Z7716,Z980⟩,⟨(R Z1734 u38 38),(R Z5410 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2532 49),Z6048,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R Z7069 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1191,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1191,Z1191⟩,⟨(R u39 Z2001 39),(R (R Z5529 u60 60) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2760 u38 38),Z6228,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4243 u60 60) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1355,Z1355⟩,⟨Z2233,(R (R Z5644 u60 60) u124 124),Z2233,Z2233⟩,⟨(R Z2970 u60 60),Z6414,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4699 u60 60) u124 124),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u12 Z585 12)⟩,⟨(R u93 Z1493 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z5841,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,Z6636,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z6849,(R u1 Z44 1)⟩,⟨Z999,Z4847,Z7757,Z999⟩,⟨Z1819,(R Z5430 u127 127),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6088,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3984,Z7101,(R u102 Z282 102)⟩,⟨(R u24 Z1209 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2115 109),(R (R Z5550 u100 100) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u102 Z2780 102),Z6282,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u12 Z470 12),Z4342,Z7383,(R u12 Z470 12)⟩,⟨Z1390,(R Z5212 u100 100),Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3012,Z6498,Z3012,Z3012⟩⟩,⟨⟨Z714,(R Z4730 u127 127),(R (R Z7486 u16 16) u80 80),Z714⟩,⟨(R u29 Z1509 29),(R Z5323 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),(R (R Z5863 u60 60) u124 124),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3437,Z6696,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z6868 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4887,(R Z7786 u64 64),(R u93 Z1082 93)⟩,⟨Z1835,Z5459,Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z6132,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4042,(R (R Z7188 u16 16) u80 80),(R u39 Z310 39)⟩,⟨(R u24 Z1227 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2166,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2166,Z2166⟩,⟨Z2840,(R (R Z6323 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u76 76),Z4450,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z509 u76 76)⟩,⟨Z1415,Z5243,Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R (R Z5716 u100 100) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6544,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z776,Z4770,(R Z7551 u64 64),Z776⟩,⟨(R u29 Z1557 29),(R Z5347 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3491,Z6772,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R (R Z6941 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),(R Z5063 u100 100),(R Z7822 u64 64),(R Z1142 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5497,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z6176 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4178 u60 60) u124 124),(R (R Z7271 u64 64) u104 104),(R Z350 u103 103)⟩,⟨Z1328,Z5173,Z1328,Z1328⟩,⟨Z2199,(R Z5607 u127 127),Z2199,Z2199⟩,⟨(R (R Z2889 u88 88) u104 104),Z6364,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z557,Z4547,(R (R Z7446 u16 16) u80 80),Z557⟩,⟨(R u29 Z1471 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5748,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,Z6588,Z3306,Z3306⟩⟩,⟨⟨Z926,Z4799,(R Z7689 u104 104),Z926⟩,⟨Z1645,(R Z5371 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z6793,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R Z6831 u104 104),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),Z4827,(R Z7732 u64 64),(R Z985 u84 84)⟩,⟨(R u102 Z1755 102),(R (R Z5414 u84 84) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2552 113),Z6060,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5090,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2038 39),Z5535,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u102 Z2768 102),Z6240,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4250 u127 127),Z7313,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1359,(R Z5196 u84 84),Z1359,Z1359⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨Z2989,Z6422,Z2989,Z2989⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4710 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5308,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5849 u127 127),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3352,Z6648,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z6854,(R u65 Z64 65)⟩,⟨Z1003,(R (R Z4856 u60 60) u124 124),(R Z7770 u104 104),Z1003⟩,⟨Z1823,Z5437,Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6096,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3994,Z7124,(R u102 Z286 102)⟩,⟨(R u24 Z1213 24),Z5116,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2133,(R Z5571 u127 127),Z2133,Z2133⟩,⟨Z2796,(R (R Z6300 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z476,(R (R Z4359 u60 60) u124 124),(R (R Z7400 u16 16) u80 80),Z476⟩,⟨Z1394,(R Z5221 u127 127),Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5694,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3041,Z6512,Z3041,Z3041⟩⟩,⟨⟨(R Z721 u80 80),Z4754,Z7494,(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5328 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z5870 u60 60) u124 124) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,(R Z6730 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,Z6874,(R u1 Z101 1)⟩,⟨(R u24 Z1096 24),(R (R Z4895 u60 60) u124 124),(R (R Z7802 u64 64) u104 104),(R u24 Z1096 24)⟩,⟨Z1840,(R Z5463 u127 127),Z1840,Z1840⟩,⟨Z2644,(R Z6140 u104 104),Z2644,Z2644⟩⟩,⟨⟨(R u39 Z320 39),(R Z4048 u127 127),(R (R Z7198 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u93 Z1281 93),Z5141,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,Z5593,Z2177,Z2177⟩,⟨Z2846,(R (R Z6330 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z513 12),Z4462,(R (R Z7421 u16 16) u80 80),(R u12 Z513 12)⟩,⟨(R u12 Z1421 12),Z5247,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z5736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),Z6554,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4781 u60 60) u124 124),Z7588,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5351 u84 84) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2500 49),Z5978,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3498,(R (R Z6780 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3830,Z7004,(R u12 Z158 12)⟩,⟨Z1146,Z5069,Z7833,Z1146⟩,⟨(R u102 Z1975 102),Z5501,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2708 113),Z6190,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4184,Z7284,Z354⟩,⟨Z1337,(R Z5177 u127 127),Z1337,Z1337⟩,⟨Z2209,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2209,Z2209⟩,⟨Z2893,Z6378,Z2893,Z2893⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4580 u60 60) u100 100) u124 124),(R (R Z7451 u16 16) u80 80),(R Z561 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5273 u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),(R Z5752 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6602 u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4803 u100 100),(R Z7697 u104 104),(R Z931 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5380 u84 84) u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6018,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z6799,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z6807,(R u1 Z8 1)⟩,⟨Z941,Z4811,(R Z7704 u64 64),Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6030,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3852,Z7037,(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1155 24),(R Z5075 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1987 39),(R (R Z5506 u60 60) u124 124),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2734,(R Z6202 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z363 24),(R Z4215 u100 100),(R (R Z7297 u16 16) u80 80),(R u24 Z363 24)⟩,⟨Z1345,(R Z5182 u127 127),Z1345,Z1345⟩,⟨Z2219,(R (R Z5635 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z6392,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4664 u60 60) u124 124),(R (R Z7456 u16 16) u80 80),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z5780 u60 60) u100 100) u124 124),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3319,(R Z6614 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z6840 u104 104),(R u1 Z37 1)⟩,⟨Z992,Z4836,(R Z7742 u104 104),Z992⟩,⟨Z1789,(R Z5421 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z6072 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3883,(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z270 u38 38)⟩,⟨(R u24 Z1202 24),(R Z5101 u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2049,Z5540,Z2049,Z2049⟩,⟨Z2773,Z6258,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7351,(R u65 Z441 65)⟩,⟨Z1376,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1376,Z1376⟩,⟨Z2243,Z5656,Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z6434,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4716,(R (R Z7474 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5313 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,Z6666,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R Z6859 u104 104),(R u65 Z69 65)⟩,⟨(R u24 Z1008 24),(R Z4863 u100 100),(R (R Z7775 u64 64) u104 104),(R u24 Z1008 24)⟩,⟨Z1828,(R Z5442 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4008,Z7154,(R u102 Z291 102)⟩,⟨(R u24 Z1218 24),Z5123,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,(R Z5576 u127 127),Z2156,Z2156⟩,⟨Z2820,(R (R Z6312 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z502,Z4406,(R (R Z7406 u16 16) u80 80),Z502⟩,⟨Z1408,(R (R Z5232 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z5702 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z6524,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4761,Z7512,(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5335 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5956,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3462,Z6741,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z6883 u64 64),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z4902 u60 60) u124 124) u127 127),(R Z7808 u104 104),(R u24 Z1111 24)⟩,⟨(R u102 Z1956 102),(R (R Z5472 u100 100) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2652 u60 60),Z6154,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z332,Z4138,Z7210,Z332⟩,⟨(R u93 Z1299 93),Z5146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R Z5598 u100 100),Z2185,Z2185⟩,⟨(R u24 Z2856 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z524,(R (R Z4502 u60 60) u124 124),(R (R Z7437 u16 16) u80 80),Z524⟩,⟨Z1440,(R (R Z5255 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z5741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z6572 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4788 u84 84),Z7614,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5359 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z5992,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R Z6786 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z6811,(R u65 Z21 65)⟩,⟨Z960,Z4820,(R Z7710 u104 104),Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5407 u84 84) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3861,Z7064,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1186,(R Z5082 u84 84),Z1186,Z1186⟩,⟨(R u39 Z1996 39),(R (R Z5518 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2755 u38 38),Z6218,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z4239,(R (R Z7301 u16 16) u80 80),(R u24 Z372 24)⟩,⟨Z1349,Z5188,Z1349,Z1349⟩,⟨Z2223,(R (R Z5640 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2952,Z6408,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z579 12),(R Z4670 u127 127),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1490 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R (R Z5787 u60 60) u100 100) u124 124) u127 127),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3331,(R Z6624 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z6846,(R u1 Z41 1)⟩,⟨(R u24 Z996 24),Z4844,(R Z7746 u104 104),(R u24 Z996 24)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5427,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z3963 u60 60) u124 124),Z7089,Z276⟩,⟨(R u24 Z1206 24),Z5108,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2084 45),(R Z5547 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u102 Z2777 102),Z6270,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z459,Z4326,(R Z7370 u104 104),Z459⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨Z2253,Z5661,Z2253,Z2253⟩,⟨(R Z2998 u124 124),Z6442,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4726 u60 60) u124 124) u127 127),(R (R Z7481 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5320 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5860 u60 60) u124 124),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3432,Z6680,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z6863,Z88⟩,⟨(R u93 Z1070 93),(R (R Z4867 u100 100) u127 127),(R Z7781 u64 64),(R u93 Z1070 93)⟩,⟨Z1832,(R Z5453 u127 127),Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6120,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z4036,(R (R Z7173 u16 16) u80 80),Z300⟩,⟨(R u24 Z1223 24),Z5127,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2160,(R (R Z5581 u60 60) u124 124),Z2160,Z2160⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4416,(R (R Z7412 u16 16) u80 80),(R Z506 u76 76)⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z5707 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6538 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4767 u127 127),(R Z7530 u64 64),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5964,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3467,(R (R Z6764 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R (R Z6935 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1131,Z5060,(R (R Z7816 u64 64) u104 104),Z1131⟩,⟨(R u102 Z1968 102),(R Z5493 u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6170,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z347,Z4167,(R Z7256 u64 64),Z347⟩,⟨Z1322,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1322,Z1322⟩,⟨Z2189,Z5604,Z2189,Z2189⟩,⟨Z2868,Z6358,Z2868,Z2868⟩⟩,⟨⟨Z554,Z4538,(R (R (R Z7443 u16 16) u64 64) u80 80),Z554⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5261,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z5745,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z6580,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z906,(R Z4795 u84 84),(R Z7622 u64 64),Z906⟩,⟨Z1606,(R Z5368 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6000 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R (R Z6790 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z6817 u64 64),(R u65 Z26 65)⟩,⟨Z981,Z4824,(R Z7717 u64 64),Z981⟩,⟨(R Z1735 u38 38),(R (R Z5411 u84 84) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2549 113),Z6050,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R (R Z7071 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1193,(R Z5086 u84 84),Z1193,Z1193⟩,⟨(R u39 Z2035 39),Z5530,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2762,(R (R Z6234 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4246,(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,(R Z5192 u127 127),Z1356,Z1356⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨Z2978,Z6416,Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4700 u60 60) u124 124),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5305,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5842 u127 127),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3339,Z6638,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z6850,(R u1 Z45 1)⟩,⟨(R u24 Z1000 24),(R Z4848 u127 127),(R Z7758 u64 64),(R u24 Z1000 24)⟩,⟨Z1820,Z5431,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6090,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3990,(R Z7106 u64 64),(R u102 Z283 102)⟩,⟨(R u24 Z1210 24),Z5113,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2116 109),Z5568,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2782,(R (R Z6294 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z471 12),Z4354,(R Z7387 u64 64),(R u12 Z471 12)⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2269,(R (R Z5690 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3016,Z6500,Z3016,Z3016⟩⟩,⟨⟨(R Z718 u80 80),(R Z4731 u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u16 16),(R (R Z5866 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,Z6704,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,Z6869,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R Z4888 u127 127),(R Z7790 u64 64),(R u93 Z1083 93)⟩,⟨Z1836,Z5460,Z1836,Z1836⟩,⟨Z2626,Z6134,Z2626,Z2626⟩⟩,⟨⟨Z314,Z4043,(R (R Z7191 u16 16) u80 80),Z314⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨Z2171,(R Z5586 u127 127),Z2171,Z2171⟩,⟨Z2841,(R (R Z6324 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z510,(R (R Z4457 u60 60) u124 124),(R (R Z7416 u16 16) u80 80),Z510⟩,⟨(R u12 Z1416 12),(R (R Z5244 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),Z5732,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6546,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z830,Z4773,Z7552,Z830⟩,⟨(R u29 Z1564 29),(R Z5348 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,Z6773,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R (R Z6944 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),Z5066,Z7828,(R Z1143 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5498 u127 127),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6180,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4179 u60 60) u124 124),Z7275,(R Z351 u103 103)⟩,⟨Z1330,Z5174,Z1330,Z1330⟩,⟨Z2203,(R Z5611 u100 100),Z2203,Z2203⟩,⟨(R (R Z2890 u88 88) u104 104),Z6366,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z558,(R Z4563 u100 100),(R (R Z7447 u16 16) u80 80),Z558⟩,⟨(R u29 Z1472 29),Z5266,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),(R Z5749 u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3310,Z6592,Z3310,Z3310⟩⟩,⟨⟨Z927,Z4800,Z7690,Z927⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5376 u84 84) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z6795,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,Z6832,(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R Z4828 u100 100),(R Z7733 u104 104),(R Z986 u84 84)⟩,⟨(R u102 Z1756 102),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2553 113),Z6062,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3879,(R (R Z7075 u16 16) u80 80),Z244⟩,⟨(R Z1197 u88 88),Z5091,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2039 39),Z5536,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2769,Z6242,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4254 u84 84),Z7344,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1360,(R Z5197 u84 84),Z1360,Z1360⟩,⟨Z2239,(R Z5649 u127 127),Z2239,Z2239⟩,⟨Z2990,Z6424,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4711 u60 60) u124 124),(R (R Z7470 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5309 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,Z6656,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z6855 u64 64),(R u65 Z65 65)⟩,⟨Z1004,Z4857,(R Z7771 u104 104),Z1004⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6102,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z287,Z3999,(R Z7136 u64 64),Z287⟩,⟨(R u24 Z1214 24),(R Z5117 u100 100),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2136,Z5572,Z2136,Z2136⟩,⟨(R u39 Z2797 39),(R (R Z6306 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z478,Z4364,(R (R Z7402 u16 16) u80 80),Z478⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5695 u60 60) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3045,Z6516,Z3045,Z3045⟩⟩,⟨⟨Z722,Z4755,Z7495,Z722⟩,⟨(R u93 Z1530 93),(R Z5329 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5871 u127 127),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3455,(R (R Z6733 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z6875,(R u1 Z102 1)⟩,⟨(R u24 Z1099 24),Z4896,(R Z7803 u104 104),(R u24 Z1099 24)⟩,⟨Z1844,(R Z5466 u100 100),Z1844,Z1844⟩,⟨Z2647,Z6142,Z2647,Z2647⟩⟩,⟨⟨Z321,Z4124,(R (R Z7199 u16 16) u80 80),Z321⟩,⟨(R u93 Z1286 93),Z5142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,Z5594,Z2178,Z2178⟩,⟨(R u24 Z2847 24),(R (R Z6334 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z518 12),Z4463,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u12 Z518 12)⟩,⟨Z1424,(R Z5248 u100 100),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z5737 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z6556,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4783 u127 127),(R Z7596 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5352 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2502 49),Z5980,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3500,(R (R Z6782 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3842,(R (R Z7015 u64 64) u104 104),(R u12 Z159 12)⟩,⟨(R Z1147 u88 88),(R (R Z5070 u60 60) u124 124),(R Z7836 u64 64),(R Z1147 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5502 u127 127),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2713 113),Z6192,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4188 u127 127),(R Z7286 u64 64),(R u24 Z356 24)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨Z2210,(R Z5615 u100 100),Z2210,Z2210⟩,⟨(R u49 Z2895 49),Z6380,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4583 u100 100),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u127 127),(R Z6604 u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4806,Z7698,(R Z932 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5381 u84 84) u100 100) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6020,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,Z6800,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z6808,(R u1 Z18 1)⟩,⟨Z957,(R Z4812 u127 127),(R Z7705 u104 104),Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5402 u84 84) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6034,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3854,Z7050,(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1158 24),(R Z5077 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1989 39),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2743,Z6206,Z2743,Z2743⟩⟩,⟨⟨(R u24 Z365 24),Z4226,(R (R Z7298 u16 16) u80 80),(R u24 Z365 24)⟩,⟨Z1346,(R (R Z5184 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2220,Z5636,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z6394,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4666,(R (R Z7457 u16 16) u80 80),(R u12 Z573 12)⟩,⟨(R u93 Z1487 93),Z5296,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5783 u60 60) u100 100) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,(R Z6616 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z6843,(R u1 Z38 1)⟩,⟨Z993,(R Z4837 u127 127),(R Z7743 u104 104),Z993⟩,⟨Z1811,Z5424,Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z6074,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3884,Z7082,(R Z272 u38 38)⟩,⟨(R u24 Z1203 24),Z5103,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2050,(R Z5541 u127 127),Z2050,Z2050⟩,⟨(R u102 Z2774 102),Z6260,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7353,(R u65 Z446 65)⟩,⟨Z1380,(R Z5206 u84 84),Z1380,Z1380⟩,⟨(R u12 Z2246 12),Z5658,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2995 u124 124),Z6436,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4722 u60 60) u124 124),(R (R Z7475 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5314 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,Z6668,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z6860 u104 104),(R u65 Z70 65)⟩,⟨Z1009,(R Z4864 u100 100),Z7776,Z1009⟩,⟨Z1829,Z5443,Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z6114,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4011 u100 100),(R Z7157 u64 64),(R u102 Z292 102)⟩,⟨(R u24 Z1219 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2157,Z5577,Z2157,Z2157⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6314 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z503,(R (R Z4410 u60 60) u124 124),(R (R Z7407 u16 16) u80 80),Z503⟩,⟨Z1409,(R Z5234 u127 127),Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R Z5704 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6528,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z750,Z4764,Z7515,Z750⟩,⟨(R u93 Z1535 93),(R Z5336 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2484 u80 80),Z5958,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3463,Z6742,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z6886 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1114,(R Z4903 u127 127),(R (R Z7811 u64 64) u104 104),Z1114⟩,⟨(R u102 Z1957 102),Z5488,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2653 u60 60),Z6156,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z334,Z4147,Z7212,Z334⟩,⟨Z1304,(R Z5147 u127 127),Z1304,Z1304⟩,⟨Z2186,Z5601,Z2186,Z2186⟩,⟨(R u24 Z2859 24),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z531,(R (R Z4503 u60 60) u124 124),(R (R Z7438 u16 16) u80 80),Z531⟩,⟨(R (R Z1460 u76 76) u84 84),Z5256,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),(R Z5742 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z6574,Z3209,Z3209⟩⟩,⟨⟨Z883,(R (R Z4789 u84 84) u100 100),Z7615,Z883⟩,⟨(R u93 Z1590 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z5994,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R (R Z6787 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z6812,(R u65 Z22 65)⟩,⟨Z962,Z4821,(R (R Z7711 u64 64) u104 104),Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5408 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3866,(R Z7067 u64 64),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1187,(R Z5083 u84 84),Z1187,Z1187⟩,⟨(R u39 Z1998 39),Z5526,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2757 u38 38),Z6220,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4241 u60 60) u124 124),(R (R Z7302 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1353,(R Z5189 u127 127),Z1353,Z1353⟩,⟨Z2224,Z5641,Z2224,Z2224⟩,⟨Z2965,Z6410,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4682 u60 60) u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),Z5301,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R (R Z5788 u100 100) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6630,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z6847 u64 64),(R u1 Z42 1)⟩,⟨Z997,Z4845,(R (R Z7747 u64 64) u104 104),Z997⟩,⟨(R Z1815 u100 100),(R (R Z5428 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2577 49),Z6084,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3980,Z7091,(R u102 Z277 102)⟩,⟨(R u24 Z1207 24),Z5110,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2107,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2107,Z2107⟩,⟨Z2778,Z6278,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z460 12),Z4328,(R Z7371 u104 104),(R u12 Z460 12)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨(R u12 Z2255 12),(R Z5662 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,Z6444,Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4727 u60 60) u124 124) u127 127),(R (R Z7484 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5321 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2435,Z2435⟩,⟨Z3433,Z6690,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z6864,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4885,Z7782,(R u93 Z1076 93)⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z6128,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,(R (R Z4038 u60 60) u124 124),Z7179,Z308⟩,⟨(R u24 Z1224 24),Z5131,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2162,(R Z5583 u127 127),Z2162,Z2162⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6321 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4431 u100 100),(R (R Z7413 u16 16) u80 80),(R Z507 u76 76)⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R Z5711 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6540 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4768 u84 84),Z7534,(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5345 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z5966,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z6765,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R (R (R Z6938 u16 16) u80 80) u104 104),(R u65 Z127 65)⟩,⟨Z1139,Z5061,(R (R Z7817 u64 64) u104 104),Z1139⟩,⟨(R u102 Z1969 102),Z5495,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6173 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z348 u103 103),Z4170,Z7262,(R Z348 u103 103)⟩,⟨Z1323,(R Z5155 u100 100),Z1323,Z1323⟩,⟨Z2197,(R (R Z5605 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2871,Z6360,Z2871,Z2871⟩⟩,⟨⟨Z555,(R (R Z4542 u60 60) u124 124),(R (R Z7444 u16 16) u80 80),Z555⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5263,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2329,(R Z5746 u127 127),Z2329,Z2329⟩,⟨Z3304,Z6584,Z3304,Z3304⟩⟩,⟨⟨Z907,(R (R (R Z4796 u60 60) u84 84) u124 124),(R Z7629 u64 64),Z907⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5369 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6004,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3559,(R (R Z6791 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z6829,(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R Z4825 u127 127),Z7718,(R Z983 u84 84)⟩,⟨Z1736,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6052,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R (R Z7072 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1194,(R (R Z5087 u84 84) u127 127),Z1194,Z1194⟩,⟨(R u39 Z2036 39),(R Z5531 u127 127),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u102 Z2763 102),(R (R Z6236 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4247,Z7309,(R (R Z402 u88 88) u104 104)⟩,⟨Z1357,(R Z5193 u84 84),Z1357,Z1357⟩,⟨Z2236,(R Z5646 u127 127),Z2236,Z2236⟩,⟨Z2979,(R Z6418 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4702,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5306 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z6640,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z6851,(R u65 Z62 65)⟩,⟨(R u24 Z1001 24),Z4852,(R Z7765 u64 64),(R u24 Z1001 24)⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6092,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,Z3991,Z7119,Z284⟩,⟨(R u24 Z1211 24),(R Z5114 u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 Z2121 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R (R Z6296 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z472 12),Z4355,(R Z7394 u64 64),(R u12 Z472 12)⟩,⟨Z1392,Z5218,Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u100 100),Z5691,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3018,(R Z6504 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z719 u80 80),(R Z4732 u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5867 u60 60) u124 124) u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,(R (R Z6716 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,Z6872,(R u1 Z99 1)⟩,⟨Z1091,(R (R Z4891 u60 60) u124 124),(R Z7793 u64 64),Z1091⟩,⟨Z1837,(R (R Z5461 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2628,Z6136,Z2628,Z2628⟩⟩,⟨⟨(R u39 Z315 39),Z4044,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u39 Z315 39)⟩,⟨(R u29 Z1255 29),(R Z5137 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z5587,Z2175,Z2175⟩,⟨Z2843,(R (R Z6326 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4458 u60 60) u124 124),(R (R Z7417 u16 16) u80 80),(R Z511 u76 76)⟩,⟨Z1418,Z5245,Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z5734,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6548,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4774 u100 100),(R Z7556 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,Z6774,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z6950,Z139⟩,⟨(R Z1144 u88 88),Z5067,(R Z7829 u64 64),(R Z1144 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5499,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4180 u60 60) u124 124),Z7278,(R Z352 u103 103)⟩,⟨Z1335,(R (R Z5175 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2205,(R Z5612 u100 100),Z2205,Z2205⟩,⟨(R (R Z2891 u88 88) u104 104),Z6368,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4577 u60 60) u100 100) u124 124),(R (R Z7448 u16 16) u80 80),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5267 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6594,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z929,Z4801,Z7691,Z929⟩,⟨(R Z1654 u88 88),(R (R Z5378 u84 84) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6014,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z6796,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3656,Z6833,(R u65 Z34 65)⟩,⟨Z988,Z4831,Z7738,Z988⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2554 113),Z6066,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3880,(R (R Z7077 u16 16) u80 80),Z247⟩,⟨(R Z1198 u88 88),Z5096,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2040 39),Z5537,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u102 Z2770 102),Z6244,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4256 u84 84),(R Z7345 u104 104),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z5198 u84 84) u100 100),Z1368,Z1368⟩,⟨Z2240,(R (R Z5650 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2991,Z6426,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4712 u60 60) u124 124),(R (R Z7471 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z6658,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z6856 u104 104),(R u65 Z66 65)⟩,⟨Z1005,(R Z4858 u127 127),(R Z7772 u104 104),Z1005⟩,⟨Z1825,Z5439,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6106,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4003,Z7138,(R u102 Z288 102)⟩,⟨(R u24 Z1215 24),Z5120,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2146,Z5573,Z2146,Z2146⟩,⟨(R u39 Z2801 39),(R (R Z6308 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z491,Z4378,(R (R (R Z7403 u16 16) u80 80) u104 104),Z491⟩,⟨Z1396,(R Z5225 u100 100),Z1396,Z1396⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5697 u127 127),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6518,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4756,Z7496,Z724⟩,⟨(R u93 Z1531 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2467,Z2467⟩,⟨Z3456,Z6734,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R Z6877 u64 64),(R u1 Z103 1)⟩,⟨Z1105,(R (R Z4898 u60 60) u124 124),(R Z7804 u104 104),Z1105⟩,⟨Z1871,(R Z5467 u100 100),Z1871,Z1871⟩,⟨(R Z2649 u60 60),Z6146,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z328,Z4132,(R (R Z7200 u16 16) u80 80),Z328⟩,⟨(R u93 Z1287 93),Z5143,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5595 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u24 Z2850 24),(R (R Z6336 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u12 Z519 12),Z4469,(R (R Z7434 u16 16) u80 80),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),Z5252,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z6558,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u84 84),(R Z7606 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5353 u84 84) u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (R Z6783 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z160,Z3843,(R Z7021 u64 64),Z160⟩,⟨Z1148,Z5071,(R Z7839 u64 64),Z1148⟩,⟨(R u39 Z1978 39),(R (R Z5503 u60 60) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2714 113),Z6194,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,(R Z4191 u84 84),(R (R Z7293 u16 16) u80 80),Z357⟩,⟨Z1342,Z5179,Z1342,Z1342⟩,⟨Z2211,(R (R Z5616 u100 100) u127 127),Z2211,Z2211⟩,⟨(R u49 Z2907 49),Z6384,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4584 u100 100),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5275 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5774 u100 100),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6606 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z933 u84 84),Z4808,Z7699,(R Z933 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5397 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6022,Z2522,Z2522⟩,⟨Z3595,Z6801,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z6809,(R u65 Z19 65)⟩,⟨Z958,Z4815,(R Z7706 u104 104),Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5404 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6036,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3855,(R (R Z7053 u16 16) u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1167,(R (R Z5078 u84 84) u100 100),Z1167,Z1167⟩,⟨(R u39 Z1990 39),(R Z5508 u127 127),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2749,Z6210,Z2749,Z2749⟩⟩,⟨⟨Z366,Z4227,(R (R (R Z7299 u16 16) u80 80) u104 104),Z366⟩,⟨Z1347,Z5185,Z1347,Z1347⟩,⟨Z2221,(R Z5637 u127 127),Z2221,Z2221⟩,⟨Z2942,Z6396,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),Z4667,(R (R Z7459 u16 16) u80 80),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),(R Z5297 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R (R Z5785 u100 100) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,(R Z6620 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z6844,(R u1 Z39 1)⟩,⟨(R u24 Z994 24),Z4838,(R Z7744 u104 104),(R u24 Z994 24)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5425,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2574,Z6076,Z2574,Z2574⟩⟩,⟨⟨(R Z273 u38 38),Z3885,Z7085,(R Z273 u38 38)⟩,⟨(R u24 Z1204 24),Z5104,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2056 u38 38),(R Z5544 u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2775,(R Z6262 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z4314,Z7356,(R u65 Z447 65)⟩,⟨Z1383,(R (R Z5207 u84 84) u127 127),Z1383,Z1383⟩,⟨(R u12 Z2249 12),Z5659,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),Z6438,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4723 u60 60) u124 124),(R (R Z7477 u16 16) u80 80),Z671⟩,⟨(R u29 Z1504 29),(R Z5316 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z5858,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3395,(R Z6670 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z6861 u104 104),(R u65 Z71 65)⟩,⟨Z1042,(R (R (R Z4865 u60 60) u100 100) u124 124),Z7778,Z1042⟩,⟨Z1830,Z5449,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6116,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4023,(R Z7162 u64 64),(R u102 Z293 102)⟩,⟨(R u24 Z1220 24),Z5125,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2158,(R (R Z5578 u60 60) u124 124),Z2158,Z2158⟩,⟨(R Z2835 u127 127),(R (R Z6316 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z504,(R (R Z4411 u60 60) u124 124),(R (R Z7409 u16 16) u80 80),Z504⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,Z6534,Z3105,Z3105⟩⟩,⟨⟨Z768,(R (R Z4765 u60 60) u124 124),Z7516,Z768⟩,⟨(R u93 Z1536 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5960,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3464,Z6743,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R (R Z6917 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1120,(R Z5057 u84 84),(R Z7813 u104 104),Z1120⟩,⟨(R u102 Z1960 102),(R (R Z5491 u60 60) u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2654 u60 60),Z6162,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z340,(R Z4152 u100 100),Z7243,Z340⟩,⟨Z1307,(R Z5151 u100 100),Z1307,Z1307⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨(R Z2861 u64 64),Z6350,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z550,(R Z4515 u100 100),(R (R Z7439 u16 16) u80 80),Z550⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5257 u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),Z5743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),Z6576,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z894,(R Z4792 u84 84),(R Z7617 u64 64),Z894⟩,⟨(R u93 Z1591 93),(R Z5361 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z5996,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R (R Z6788 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z6813,(R u65 Z24 65)⟩,⟨Z979,Z4822,Z7712,Z979⟩,⟨Z1712,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6046,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R (R Z7068 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1190,(R Z5084 u84 84),Z1190,Z1190⟩,⟨(R u39 Z1999 39),Z5527,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2758 u38 38),Z6224,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨Z380,(R (R Z4242 u60 60) u124 124),(R (R Z7303 u16 16) u80 80),Z380⟩,⟨Z1354,(R (R Z5190 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2230,(R Z5642 u127 127),Z2230,Z2230⟩,⟨(R Z2968 u60 60),Z6412,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4683 u60 60) u124 124),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1492 93),(R Z5302 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z5840 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3335,Z6632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R Z6848 u104 104),(R u1 Z43 1)⟩,⟨Z998,(R (R Z4846 u60 60) u124 124),(R Z7753 u64 64),Z998⟩,⟨(R Z1817 u103 103),Z5429,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z6086,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3983,Z7100,Z281⟩,⟨(R u24 Z1208 24),Z5111,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2110 109),(R Z5549 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u102 Z2779 102),Z6280,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z465,(R Z4331 u100 100),(R (R Z7376 u64 64) u104 104),Z465⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R u12 Z2257 12),(R Z5666 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3011,Z6494,Z3011,Z3011⟩⟩,⟨⟨Z696,(R (R (R Z4728 u60 60) u124 124) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z696⟩,⟨(R u29 Z1508 29),(R Z5322 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2446,(R Z5862 u127 127),Z2446,Z2446⟩,⟨Z3434,Z6694,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,Z6865,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z4886 u60 60) u124 124),Z7785,(R u93 Z1077 93)⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6130,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4039 u60 60) u124 124),(R Z7180 u104 104),(R u39 Z309 39)⟩,⟨(R u24 Z1226 24),Z5132,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2164,(R (R Z5584 u60 60) u124 124),Z2164,Z2164⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6322 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z508 u76 76),Z4442,(R (R Z7414 u16 16) u80 80),(R Z508 u76 76)⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6542,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4769,Z7546,(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5346 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z5968,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z6771 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R (R Z6939 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1140,Z5062,Z7818,Z1140⟩,⟨(R u102 Z1970 102),(R (R Z5496 u60 60) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z6174 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4176,(R Z7269 u104 104),(R Z349 u103 103)⟩,⟨Z1327,(R (R Z5156 u100 100) u127 127),Z1327,Z1327⟩,⟨Z2198,Z5606,Z2198,Z2198⟩,⟨Z2877,Z6362,Z2877,Z2877⟩⟩,⟨⟨Z556,(R (R Z4543 u60 60) u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),Z556⟩,⟨(R u29 Z1468 29),Z5264,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3305,Z6586,Z3305,Z3305⟩⟩,⟨⟨Z908,(R (R Z4798 u84 84) u127 127),Z7688,Z908⟩,⟨Z1639,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,Z6830,(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z4826,(R Z7722 u64 64),(R Z984 u84 84)⟩,⟨(R Z1737 u38 38),(R Z5413 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2551 113),Z6058,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R (R Z7073 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z5089,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2037 39),(R Z5532 u100 100),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2764,Z6238,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4248,Z7311,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z5194 u84 84),Z1358,Z1358⟩,⟨Z2237,(R (R Z5647 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2982,(R Z6420 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4706 u127 127),(R (R Z7468 u16 16) u80 80),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z6644,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z6853,(R u65 Z63 65)⟩,⟨(R u24 Z1002 24),Z4855,(R Z7769 u104 104),(R u24 Z1002 24)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6094,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3992,(R Z7120 u104 104),Z285⟩,⟨(R u24 Z1212 24),Z5115,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2122 109),Z5570,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2795 39),(R (R Z6298 u16 16) u80 80),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4358 u60 60) u124 124),(R (R Z7398 u16 16) u80 80),(R u12 Z475 12)⟩,⟨Z1393,(R (R Z5219 u60 60) u124 124),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5692 u127 127),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z6508,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4752 u84 84),Z7490,(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5327 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5869 u60 60) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,Z6726,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R Z6873 u64 64),(R u1 Z100 1)⟩,⟨Z1095,Z4894,(R Z7797 u104 104),Z1095⟩,⟨Z1838,Z5462,Z1838,Z1838⟩,⟨Z2640,(R Z6138 u104 104),Z2640,Z2640⟩⟩,⟨⟨(R u39 Z318 39),(R Z4046 u127 127),(R (R Z7195 u16 16) u80 80),(R u39 Z318 39)⟩,⟨Z1278,(R Z5138 u100 100),Z1278,Z1278⟩,⟨Z2176,Z5592,Z2176,Z2176⟩,⟨(R u24 Z2844 24),(R (R Z6328 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,(R (R Z4459 u60 60) u124 124),(R (R Z7419 u16 16) u80 80),Z512⟩,⟨(R u12 Z1419 12),(R Z5246 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),Z6552,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4780,Z7582,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5350 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z5976,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,(R (R Z6779 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R Z6951 u104 104),Z141⟩,⟨(R Z1145 u88 88),Z5068,(R Z7831 u64 64),(R Z1145 u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5500 u60 60) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2705,Z6184,Z2705,Z2705⟩⟩,⟨⟨Z353,Z4182,(R Z7282 u64 64),Z353⟩,⟨Z1336,Z5176,Z1336,Z1336⟩,⟨Z2206,(R Z5613 u100 100),Z2206,Z2206⟩,⟨(R (R Z2892 u88 88) u104 104),Z6376,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z7449 u16 16) u80 80),(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5271 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6596,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z930 u84 84),Z4802,(R Z7696 u64 64),(R Z930 u84 84)⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5379 u60 60) u84 84) u100 100) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6016,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,Z6797,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3680,Z6837,Z35⟩,⟨(R u24 Z990 24),Z4834,Z7739,(R u24 Z990 24)⟩,⟨Z1765,(R (R Z5417 u84 84) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6068,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,Z3881,(R (R Z7078 u16 16) u80 80),Z261⟩,⟨(R Z1199 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,Z5538,Z2047,Z2047⟩,⟨Z2771,Z6252,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u84 84),Z7346,(R u65 Z434 65)⟩,⟨Z1369,(R Z5203 u84 84),Z1369,Z1369⟩,⟨Z2241,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2241,Z2241⟩,⟨Z2992,Z6428,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4714,(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1500,Z1500⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5852 u127 127),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3372,Z6660,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z6857 u104 104),(R u65 Z67 65)⟩,⟨(R u24 Z1006 24),(R Z4861 u100 100),(R Z7773 u104 104),(R u24 Z1006 24)⟩,⟨Z1826,(R (R Z5440 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6108,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4006,Z7141,(R u102 Z289 102)⟩,⟨(R u24 Z1216 24),Z5121,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2150,(R (R Z5574 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u39 Z2807 39),(R (R Z6309 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z492,(R Z4382 u100 100),(R (R Z7404 u16 16) u80 80),Z492⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6520,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4757,Z7498,(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5333 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z5874,Z2473,Z2473⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z6880 u64 64),(R u1 Z104 1)⟩,⟨(R u24 Z1107 24),(R Z4900 u127 127),(R Z7806 u104 104),(R u24 Z1107 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5469 u100 100),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2650 u60 60),Z6148,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z329,Z4134,(R (R (R Z7201 u16 16) u64 64) u80 80),Z329⟩,⟨(R u93 Z1292 93),Z5144,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,Z5596,Z2183,Z2183⟩,⟨Z2852,(R (R Z6342 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z521 12),Z4486,(R (R Z7435 u16 16) u80 80),(R u12 Z521 12)⟩,⟨(R u12 Z1427 12),Z5253,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2321 109),Z5739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3205,Z6562,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u84 84),(R (R Z7611 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z5988,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R (R Z6784 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3847,Z7022,(R u12 Z161 12)⟩,⟨(R u24 Z1149 24),(R Z5072 u127 127),(R Z7842 u64 64),(R u24 Z1149 24)⟩,⟨(R u39 Z1983 39),Z5504,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2720 113),Z6198,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4203,(R (R Z7294 u16 16) u80 80),(R u24 Z359 24)⟩,⟨Z1343,(R (R Z5180 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2212,Z5633,Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z6386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4662 u60 60) u124 124),(R (R Z7454 u16 16) u80 80),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R (R Z5276 u100 100) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z5775 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3316 u124 124),(R Z6608 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z934,Z4809,Z7701,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5398 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z6803,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37278 ok37278)
