import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22155 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 107215269134366) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 10469228572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028805) (lf 140749300785200) (lf 7047028805) (lf 7047028805)) (lf 139104664461525)) (node (node (lf 13624254603) (lf 954868679756505152) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 100067101294636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134155184283858) (lf 140747420729364) (lf 134155184283858) (lf 134155184283858)) (lf 3244301)) (node (node (lf 46731190542357) (lf 94567664025630) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 1071971067906097184) (lf 16980386013) (lf 16980386013)) (lf 3342663)) (node (node (lf 237595) (lf 6715317487938654404632) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 85221681168398) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 1062946276330995760) (lf 7449927751) (lf 7449927751)) (lf 112161125957708))) (node (node (node (lf 2483134469) (lf 900814494413422636) (lf 2483134469) (lf 2483134469)) (node (lf 1515697) (lf 116558702215196) (lf 1515697) (lf 1515697)) (node (lf 44535388872717) (lf 1062977065811017832) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871)) (node (node (lf 86321394720901) (lf 1008918477656555596) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953460881) (lf 123156845821996) (lf 12953460881) (lf 12953460881)) (node (lf 1108003719927611542) (lf 738672804677025814) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473695)) (node (node (lf 99516339626117) (lf 11543904300) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 13422411848) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 990895282651873428) (lf 7379472332187444281368) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564855) (lf 891797948437413910) (lf 1564855) (lf 1564855)) (node (lf 15638257865) (lf 1153049061244076102) (lf 15638257865) (lf 15638257865)) (lf 774708756306296856))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 12214255646) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472298815628) (lf 8707691942095406694412) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 141304224653501)) (node (node (lf 43433863667727) (lf 1135023665269669972) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 138550143057966) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704851481) (lf 828752495148040224) (lf 5704851481) (lf 5704851481)) (lf 3457325)) (node (node (lf 47830836371463) (lf 900819990696493110) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 138552156323916) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 7674674287159932289060) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 53328528777241) (lf 9297978751853001097240) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620096901296) (lf 114357464334368) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 139104127639725) (lf 963853888912908312))) (node (node (node (lf 10268844165) (lf 864790095440904244) (lf 10268844165) (lf 10268844165)) (node (lf 8707709974640019669132) (lf 1008923970718318622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 738668408778031118) (lf 123709085524113) (lf 123709085524113)) (lf 17249050817)) (node (node (lf 11879456909) (lf 900803498022076440) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 116560312827956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 1098975073886666784) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 112159850348620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 738675560435449868) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 9076689887159191650340) (lf 7315726437) (lf 7315726437)) (lf 89620667826204)) (node (node (lf 10773348923200854310916) (lf 954846689524039704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 792724804284579878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911023) (lf 878307490923020316)))) (node (node (node (node (lf 1138821) (lf 116553870237726) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 95667980976156) (lf 15503646887) (lf 15503646887)) (node (lf 15638012103) (lf 108862053597252) (lf 15638012103) (lf 15638012103)) (lf 1135041812513980628)) (node (node (lf 24740957888523) (lf 12885450816) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 7305649324896429572116) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293461)) (node (node (lf 83418980732527781374738436) (lf 109960827043870) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 7896161332227578953792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1108013059601661984) (lf 14832803997) (lf 14832803997)) (lf 3490125)) (node (node (lf 1269899) (lf 7822122132363240767512) (lf 1269899) (lf 1269899)) (node (lf 9298023808193998979228) (lf 1062934733740933134) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6912794663) (lf 9076861030542101807152) (lf 6912794663) (lf 6912794663)) (lf 117657408553027))) (node (node (node (lf 4630814725) (lf 94568939372588) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 140753327317100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986815033)) (node (node (lf 112711552868493) (lf 13691805772) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 864786791201767470) (lf 12282405043) (lf 12282405043)) (node (lf 712789) (lf 6493992586751244533782) (lf 712789) (lf 712789)) (lf 3178789)) (node (node (lf 6641530511650192507012) (lf 95667175931950) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511056563710617616408) (lf 116561655005256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12986944728738600452128) (lf 1153012775078117412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309923)) (node (node (lf 86440483642843358226989070) (lf 783709903281045528) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96716463925156082222497824) (lf 90170355646496) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 9076870070726705397868) (lf 7181262891) (lf 7181262891)) (lf 810731500307120152))) (node (node (node (lf 1630343) (lf 918841538044854318) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 12885426206) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 6051207674188580175886) (lf 61028197523471) (lf 61028197523471)) (lf 1153060608667254972)) (node (node (lf 96216999387275) (lf 15033720928) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 100067638165556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 598041) (lf 1044925280483049504) (lf 598041) (lf 598041)) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 918839886764146752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564861) (lf 16912449614) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 9076626836764408348708) (lf 1876131) (lf 1876131)) (lf 3375485)) (node (node (lf 10625756967207516209176) (lf 7822284261949826400280) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 680003) (lf 134150821412896) (lf 680003) (lf 680003)) (lf 130307497500845) (lf 10939990040))) (node (node (node (lf 1646725) (lf 954862082686738484) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 16912449566) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 8781388847497343172622) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 1543675923) (lf 963853892805378072) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 936849882931986464) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 2214797335) (lf 116557896908878) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 85221546950668) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 8781587017975575740452) (lf 7315693637) (lf 7315693637)) (lf 13087408158)) (node (node (lf 11611185285) (lf 8265096191712208519192) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 1044926383417786406) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662547) (lf 1008913529384468508)))) (node (node (node (node (lf 1204359) (lf 1335326) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 7822284264148849655836) (lf 12416508069) (lf 12416508069)) (node (lf 15772262603) (lf 130852286480452) (lf 15772262603) (lf 15772262603)) (lf 9298262528114529304756)) (node (node (lf 9887797112474035109892) (lf 109964249645128) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106114751783085) (lf 112161729380396) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054807) (lf 9002749779680795328532) (lf 6376054807) (lf 6376054807)) (lf 3391773)) (node (node (lf 117108257235091) (lf 123154966773790) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 9298122889031309770816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1108016358136594464) (lf 6510338127) (lf 6510338127)) (lf 3178833)) (node (node (lf 51129505521685) (lf 819738698689265688) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592287) (lf 85222083821588) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 1153051259327840312) (lf 16577847527) (lf 16577847527)) (lf 1179715))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 864786790262095902) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 1107962482066194444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 860217)) (node (node (lf 6346382602072256233604) (lf 1335374) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 112161863598126) (lf 16308953267) (lf 16308953267)) (node (lf 6510272537) (lf 7674584207470803320854) (lf 6510272537) (lf 6510272537)) (lf 3326245)) (node (node (lf 7822230220957683957892) (lf 819754097892048948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 7674638258362913259556) (lf 123709958095056) (lf 123709958095056)) (lf 3342697)) (node (node (lf 86441664369572064459407374) (lf 7379508360984463310872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238511067168) (lf 101163324604448) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16040943819) (lf 864774695835664408))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 1135017065582231582) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 936826793187606542) (lf 53331750412365) (lf 53331750412365)) (lf 17248936127)) (node (node (lf 783705509597364358) (lf 16912769148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 9298023803242437673012) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 792724797103849504) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 118207768879239) (lf 12886081600) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 1044925280483311652) (lf 1892515) (lf 1892515)) (lf 3473789)) (node (node (lf 352291) (lf 900803493592891416) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 90170355908644) (lf 46734412161093) (lf 46734412161093)) (lf 1067481769849749676) (lf 89620666892316))) (node (node (node (lf 1646745) (lf 1135006073083625524) (lf 1646745) (lf 1646745)) (node (lf 61026049777679) (lf 7379508371979579588652) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9003074035555431710734) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 12013707411) (lf 85771570888732) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 1107986671322202144) (lf 6241820749) (lf 6241820749)) (lf 3227973)) (node (node (lf 3825410069) (lf 14228258900) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 1062934733606715404) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 8781695104366632828964) (lf 15906709733) (lf 15906709733)) (lf 107214061830190)) (node (node (lf 125906229502117) (lf 9298122867041077215256) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 96767425675312) (lf 44535120453701) (lf 44535120453701)) (lf 2007157) (lf 94568939094046)))) (node (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 109961632350236) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 1071965573368102982) (lf 1679437) (lf 1679437)) (lf 16577880279)) (node (node (lf 112709673787531) (lf 112161125417036) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751783057) (lf 1135001672419491884) (lf 106114751783057) (lf 106114751783057)) (node (lf 135804116066455) (lf 9003074038853966594068) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 86321931657349) (lf 864785696119324716) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 7822338331533634011208) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 6789149506826970382372) (lf 6375989279) (lf 6375989279)) (lf 3490139)) (node (node (lf 85837127663780156267462668) (lf 963853888912605208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575607) (lf 1071941933398343700) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1044949469739221060) (lf 16577781927) (lf 16577781927)) (lf 878287699444989976))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 11677319198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990906280989769868) (lf 7674584201973245181964) (lf 990906280989769868) (lf 990906280989769868)) (lf 14020088513050675216444)) (node (node (lf 7527046286980775231620) (lf 1008922875703066708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 116559910174766) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256201) (lf 1153011674626949142) (lf 6510256201) (lf 6510256201)) (lf 3260711)) (node (node (lf 30238650343447) (lf 98965710815284) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 9298113888429124780108) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589652176) (lf 9076590807967389319204) (lf 140752589652176) (lf 140752589652176)) (lf 3244399)) (node (node (lf 35736342749209) (lf 7084369463003828371480) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545776) (lf 108862053597216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792478765) (lf 918841536568459288))) (node (node (node (lf 1187975) (lf 13087653934) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 117653516173342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791076936) (lf 140747018076174) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140753998954686)) (node (node (lf 9731956877) (lf 774702708455473176) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 7822338320538517733428) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 1107976775717404704) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 963853893275631750) (lf 963880281084444744) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466523) (lf 129752774959212) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 140748494766116) (lf 1990851) (lf 1990851)) (lf 98966985793588)) (node (node (lf 1400995) (lf 9298059816646293913624) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 936838890701586468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1648378493627318318) (lf 878297595318222876))) (node (node (node (lf 2885804043) (lf 1135007172595253302) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 7896017206044386557996) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 81368424120340) (lf 7852433477) (lf 7852433477)) (lf 3482023)) (node (node (lf 1220629) (lf 900805697045331996) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 123157516910646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241755165) (lf 17180426272) (lf 6241755165) (lf 6241755165)) (lf 3162439)) (node (node (lf 12416393367) (lf 16912613500) (lf 12416393367) (lf 12416393367)) (node (lf 12953559197) (lf 85221680873486) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 9076861023945032040484) (lf 16443547813) (lf 16443547813)) (lf 107215269789760)) (node (node (lf 30239724199943) (lf 819740897712521244) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 1062946279485440048) (lf 57729796874311) (lf 57729796874311)) (lf 68727329169461) (lf 107214061027358))))) (node (node (node (node (node (lf 548883) (lf 112155286855710) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 1134992876326076444) (lf 12282355879) (lf 12282355879)) (node (lf 7047094345) (lf 101165472186424) (lf 7047094345) (lf 7047094345)) (lf 139104664461493)) (node (node (lf 13624270987) (lf 963875879145463872) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 105564659515436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960574963860) (lf 6125057704176870785044) (lf 120960574963860) (lf 120960574963860)) (lf 3293453)) (node (node (lf 46732801155093) (lf 95667175669790) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 8265060184905422045248) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 1107999865461932064) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 253979) (lf 7084252369413516525592) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 891797947900542990) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 8707755012281399296048) (lf 7449927719) (lf 7449927719)) (lf 112163273441356))) (node (node (node (lf 4630618117) (lf 900827139401121836) (lf 4630618117) (lf 4630618117)) (node (lf 1908913) (lf 9298113862040845713436) (lf 1908913) (lf 1908913)) (node (lf 59928820162573) (lf 1071984265065775208) (lf 59928820162573) (lf 59928820162573)) (lf 1112522164304265398)) (node (node (lf 95117487743109) (lf 1008918479804039244) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 138550008840236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553853078) (lf 828744798566613014) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522847)) (node (node (lf 117108525670533) (lf 1135001673762045996) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543157) (lf 1135017065582280776) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 8781397866791225835556) (lf 6510338129) (lf 6510338129)) (lf 3490145)) (node (node (lf 990895282651873420) (lf 7527046284777389129752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564847) (lf 1062934734277804054) (lf 1564847) (lf 1564847)) (node (lf 15638241481) (lf 9076861042636729712710) (lf 15638241481) (lf 15638241481)) (lf 878296495538143256))) (node (node (node (lf 1171591) (lf 900815593925050414) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 900825483422728222) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806791) (lf 9076861010750892507148) (lf 61028331806791) (lf 61028331806791)) (lf 1153060609204256988)) (node (node (lf 9961593097067773902854) (lf 14362632278) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93089501971846011145191444) (lf 7084369478396991160372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 696345) (lf 90164517175328) (lf 696345) (lf 696345)) (lf 3457327)) (node (node (lf 47832447049751) (lf 954863186225037366) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 14227767374) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 53330676293661) (lf 7379562404179991855128) (lf 53330676293661) (lf 53330676293661)) (node (lf 565315) (lf 127553751547936) (lf 565315) (lf 565315)) (lf 130307900154029) (lf 1008895936929988632))) (node (node (node (lf 1187973) (lf 864790088998453300) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 14362001438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912656949392) (lf 7305649321597894688782) (lf 114912656949392) (lf 114912656949392)) (lf 17248821441)) (node (node (lf 14026940557) (lf 918817896531591192) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 1107982273275625504) (lf 1663131) (lf 1663131)) (lf 3375425)) (node (node (lf 1253401) (lf 954875280852942924) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 747682759690207244) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1153030367264423972) (lf 7047258181) (lf 7047258181)) (lf 107212853870620)) (node (node (lf 10773348927598900822020) (lf 10201186328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 91269867536422) (lf 127008023060679) (lf 127008023060679)) (lf 131407344877742) (lf 918841536836894748)))) (node (node (node (node (lf 1204357) (lf 117653516083230) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 114359611818052) (lf 15638077641) (lf 15638077641)) (lf 1135041812513980596)) (node (node (lf 42333143932933) (lf 1135012670153392192) (lf 42333143932933) (lf 42333143932933)) (node (lf 167129056133164) (lf 9298059827641410191404) (lf 167129056133164) (lf 167129056133164)) (node (lf 134155184283796) (lf 7674584206371291693076) (lf 134155184283796) (lf 134155184283796)) (lf 3162391)) (node (node (lf 83418980840614172431630340) (lf 112159850332190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 116561118134336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 1099008059235991584) (lf 16980353229) (lf 16980353229)) (lf 3359055)) (node (node (lf 1286173) (lf 8264843990133075312664) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1071941932995690510) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1153051258790969392) (lf 16040927463) (lf 16040927463)) (lf 123156242235488))) (node (node (node (lf 1155205) (lf 94563235029036) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 900814488306286622) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 6051171644292049518604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 974905)) (node (node (lf 112710479093893) (lf 1135019267223158860) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 7822284274044454305838) (lf 12148170899) (lf 12148170899)) (node (lf 5839167513) (lf 6789140491931134230550) (lf 5839167513) (lf 5839167513)) (lf 3195173)) (node (node (lf 7822122132367603810436) (lf 954858788178526254) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 9298113886230101524552) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345490641) (lf 6789194542823244169252) (lf 141302345490641) (lf 141302345490641)) (lf 3178857)) (node (node (lf 86441664234464075638292494) (lf 95667712540696) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 11806208975238779568176) (lf 91269867290656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 9076897092324469669996) (lf 16040960235) (lf 16040960235)) (lf 819744752580083736))) (node (node (node (lf 10134610055) (lf 95668451000366) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 109956397858846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465358) (lf 738668406630514702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1139544861982818492)) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 7822284277342989189172) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 1062939679260966944) (lf 778333) (lf 778333)) (lf 3424565)) (node (node (lf 84023517546408279848181766) (lf 105562780581952) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548467) (lf 8265105231896812109908) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1153022670682914852) (lf 1925351) (lf 1925351)) (lf 3391869)) (node (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 17181138976) (lf 1630403) (lf 1630403)) (lf 139104127393965) (lf 10201096216))) (node (node (node (lf 1253521) (lf 1008905283517022260) (lf 1253521) (lf 1253521)) (node (lf 61026184060967) (lf 7527055302971760164908) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 9002749776382260445198) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 3422724115) (lf 1008889889079164952) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 105565330604086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 1044936275599491104) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 3825410071) (lf 1179726) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 891797947766325260) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 9002947946860493013028) (lf 7315693605) (lf 7315693605)) (lf 94568939913260)) (node (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 1062940781927301158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880243) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 8265006121918684200988) (lf 1368229) (lf 1368229)) (node (lf 13758980235) (lf 936857584546742342) (lf 13758980235) (lf 13758980235)) (lf 1135041811574325428)) (node (node (lf 9887797121270128132100) (lf 1008916280780783688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524526737) (lf 9298077842039919706156) (lf 97318524526737) (lf 97318524526737)) (node (lf 7986667591) (lf 9002803822876323872788) (lf 7986667591) (lf 7986667591)) (lf 3440925)) (node (node (lf 99516339626131) (lf 1179678) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 140753461166112) (lf 6510338079) (lf 6510338079)) (lf 3244369)) (node (node (lf 85835946946058649289785356) (lf 864774695634059288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309039) (lf 891797948303196180) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 936857579513495620) (lf 16040911047) (lf 16040911047)) (lf 1597584))) (node (node (node (lf 11074117765) (lf 963864884029186092) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 95662746484766) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 140746883858444) (lf 114912724082829) (lf 114912724082829)) (lf 1024123)) (node (node (lf 7526974222789667537028) (lf 639043) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 963865983540903982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 712777) (lf 8560027923010472411158) (lf 712777) (lf 712777)) (lf 3162407)) (node (node (lf 7822230220957885309060) (lf 864790094165835828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 138551887888456) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668572) (lf 8560081973902582349860) (lf 140752589668572) (lf 140752589668572)) (lf 3195245)) (node (node (lf 18144022470681) (lf 8264952076524132401176) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806208974138999439392) (lf 4563664923) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16040943787) (lf 878307490654584856))) (node (node (node (lf 13355901063) (lf 1008913530592428078) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 963882476215304222) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1062927584633028622) (lf 53331750412361) (lf 53331750412361)) (lf 17248805055)) (node (node (lf 95667176464522) (lf 16912449603) (lf 95667176464522) (lf 95667176464522)) (node (lf 103916265447589) (lf 900818886755680308) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 936839987327189024) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 118209782161559) (lf 918844284810657864) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 123159664394326) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 1062939679261229092) (lf 1990891) (lf 1990891)) (lf 3506557)) (node (node (lf 417827) (lf 7896107267041817853976) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 891802896575283236) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1135037413930401964) (lf 774708756574732316))) (node (node (node (lf 900803498022584452) (lf 1135006070465912884) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 91276186993368266130636814) (lf 7527082324569524437036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 9076861011850404134926) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 12013723795) (lf 774704907478728732) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 12214452278) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 140749836845088) (lf 8389369941) (lf 8389369941)) (lf 3260741)) (node (node (lf 3825475609) (lf 1008923973939626070) (lf 3825475609) (lf 3825475609)) (node (lf 8389107741) (lf 1071941932861472780) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 9076843009546522525732) (lf 16443580645) (lf 16443580645)) (lf 98966986424372)) (node (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 891809493645049904) (lf 4899528773) (lf 4899528773)) (lf 8389566549) (lf 94562496643102)))) (node (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908903) (lf 918820091125661724) (lf 1908903) (lf 1908903)) (node (lf 42336231399437) (lf 1044949473161969744) (lf 42336231399437) (lf 42336231399437)) (lf 16577880247)) (node (node (lf 95118293049483) (lf 112163272900684) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 116559775957036) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951430) (lf 9076861015148939018260) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3359007)) (node (node (lf 99516339658901) (lf 900814493138354220) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 112163608428616) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321431) (lf 747687702660694052) (lf 15101321431) (lf 15101321431)) (lf 3539291)) (node (node (lf 103914386137229) (lf 1008889885857398808) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 82471626735638) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 140753058463812) (lf 15503777959) (lf 15503777959)) (lf 89620398456856))) (node (node (node (lf 4764852231) (lf 1135001675037114412) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 12080021534) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 8560027917512914272268) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 14020088513050138345532)) (node (node (lf 7527046286980976582788) (lf 14227767331) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 8265105211006091182126) (lf 31339638464533) (lf 31339638464533)) (node (lf 794709) (lf 9076861016248450646038) (lf 794709) (lf 794709)) (lf 3309863)) (node (node (lf 47830836387863) (lf 1008905282241953844) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 117661435084876) (lf 12416622745) (lf 12416622745)) (node (lf 876645) (lf 1153018272636338212) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 53328528793625) (lf 7379517368183718068248) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231151800) (lf 108859906113568) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792233005) (lf 954852741401444376))) (node (node (node (lf 13490069639) (lf 1135002774548742190) (lf 13490069639) (lf 13490069639)) (node (lf 8707709976289488486564) (lf 639006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 6125057700878335901710) (lf 123709085556937) (lf 123709085556937)) (lf 140753462083774)) (node (node (lf 114908697059469) (lf 783709907710230552) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 7896125296833490157620) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 140748628738080) (lf 1827019) (lf 1827019)) (lf 3440955)) (node (node (lf 963870386017198226) (lf 1008916277358231624) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 7674737337554715590692) (lf 1990819) (lf 1990819)) (lf 89620399390744)) (node (node (lf 1466531) (lf 7822338305145354944536) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 1044925283906158628) (lf 47834058006599) (lf 47834058006599)) (lf 13503516619794991923246) (lf 810737553593761820))) (node (node (node (lf 5033287691) (lf 900827140743299136) (lf 5033287691) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 98967589650476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 1062930883167911956) (lf 5704818709) (lf 5704818709)) (lf 3514795)) (node (node (lf 29138736029715) (lf 954848892573876252) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1107994367903711264) (lf 8389369885) (lf 8389369885)) (lf 3211591)) (node (node (lf 12416393365) (lf 702645106767003672) (lf 12416393365) (lf 12416393365)) (node (lf 16980123837) (lf 738675560569667598) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 1153055656032239652) (lf 7449944167) (lf 7449944167)) (lf 109962102702152)) (node (node (lf 56628540203047) (lf 864776894657314844) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 1071953478740197424) (lf 7047028807) (lf 7047028807)) (lf 139104664576213) (lf 98966985670686))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884254) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 7527046286976412385308) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035271) (lf 936849887965347896) (lf 128107132035271) (lf 128107132035271)) (lf 139104664330421)) (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 7527172396562072010796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 6493992585651732906004) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303)) (node (node (lf 46731190509573) (lf 100065222246430) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 140751447654432) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 1286299) (lf 7379400274593406222360) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 936833944174329870) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 8707908134668730171440) (lf 7986798663) (lf 7986798663)) (lf 10939924558))) (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 1908921) (lf 117658213859356) (lf 1908921) (lf 1908921)) (node (lf 59928551661581) (lf 1071986464089030764) (lf 59928551661581) (lf 59928551661581)) (lf 974965)) (node (node (lf 95118293082253) (lf 13691543628) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 98967723868206) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1107967979624333334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178785)) (node (node (lf 117110136348821) (lf 900815592649981998) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 7896161336625625464904) (lf 3825639449) (lf 3825639449)) (node (lf 6510338081) (lf 9002758795676143108132) (lf 6510338081) (lf 6510338081)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 7822194189957278826520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1071941933532561430) (lf 1581121) (lf 1581121)) (node (lf 128108541542600) (lf 9076861048134287851600) (lf 128108541542600) (lf 128108541542600)) (lf 783715955561054232))) (node (node (node (lf 1237127) (lf 900827139535339566) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 105558351282206) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523106831) (lf 1153055654421626892) (lf 44535523106831) (lf 44535523106831)) (lf 1153060609204256956)) (node (node (lf 9961593105863866925062) (lf 14362001475) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 7379517383576880857140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794697) (lf 891802890870751264) (lf 794697) (lf 794697)) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 12214992950) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 1008923970718318670) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 53330676293657) (lf 7527136356769936703512) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 129752774836256) (lf 581699) (lf 581699)) (lf 139104127590605) (lf 1008913529116033048))) (node (node (node (lf 13490069637) (lf 900827139937992756) (lf 13490069637) (lf 13490069637)) (node (lf 1433647) (lf 1135024762163740702) (lf 1433647) (lf 1433647)) (node (lf 123159329734800) (lf 7674584203072756809742) (lf 123159329734800) (lf 123159329734800)) (lf 141304224555201)) (node (node (lf 114910844559501) (lf 83572548026392) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999920077649821850) (lf 140749299908640) (lf 999920077649821850) (lf 999920077649821850)) (lf 3408193)) (node (node (lf 1677910037) (lf 13691387980) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 792718755963994124) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 8560226089090658467876) (lf 7047258149) (lf 7047258149)) (lf 10939924510)) (node (node (lf 88255274414894044026257412) (lf 1134990677303214104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 891803996086911014) (lf 118210990497927) (lf 118210990497927)) (lf 7852679219) (lf 954852741669879836)))) (node (node (node (node (lf 1335429) (lf 123156241842206) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309112518) (lf 127553751547972) (lf 127557309112518) (lf 127557309112518)) (lf 1135041812513849524)) (node (node (lf 42334217805837) (lf 918844288233209928) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062790702) (lf 918828887218683948) (lf 167130062790702) (lf 167130062790702)) (node (lf 1761367) (lf 8560027921910960783380) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 86321931657363) (lf 9664315422) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 9298113881832055013440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1108015258624950304) (lf 14832738461) (lf 14832738461)) (lf 3408207)) (node (node (lf 18143888187405) (lf 85772107743256) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592311) (lf 738675560972320788) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 9003074058645175894072) (lf 16577798375) (lf 16577798375)) (lf 1179683))) (node (node (node (lf 1220741) (lf 107213927071788) (lf 1220741) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 963864884028997662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 9002677717688710758412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958569)) (node (node (lf 112711552835717) (lf 1135019264605519939) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 105564793733166) (lf 16308936883) (lf 16308936883)) (node (lf 6510272585) (lf 738672806824542230) (lf 6510272585) (lf 6510272585)) (lf 3227941)) (node (node (lf 7822230220957885309074) (lf 963865987433283630) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 117661166649416) (lf 12416639157) (lf 12416639157)) (node (lf 141302345474257) (lf 792723698934480932) (lf 141302345474257) (lf 141302345474257)) (lf 3211625)) (node (node (lf 86441664369572614550798358) (lf 6715425574329711493144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568160) (lf 96767425511456) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726091) (lf 1153055660864077932) (lf 15906726091) (lf 15906726091)) (lf 819738699561877528))) (node (node (node (lf 11208351879) (lf 107214061289518) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 963880277192015902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 747675606019473422) (lf 1712209) (lf 1712209)) (lf 17249001711)) (node (node (lf 783705509597364358) (lf 15033983072) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 8265006135112823734324) (lf 101716973740181) (lf 101716973740181)) (node (lf 761931) (lf 1107975676205760544) (lf 761931) (lf 761931)) (lf 3506485)) (node (node (lf 100615582834835) (lf 954868683783176256) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 891802890871013412) (lf 1990887) (lf 1990887)) (lf 3416479)) (node (node (lf 303139) (lf 8265006119719660945432) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 747687708499165220) (lf 1663171) (lf 1663171)) (lf 1135037413930598604) (lf 1134996726496591896))) (node (node (node (lf 13490135185) (lf 12080930868) (lf 13490135185) (lf 13490135185)) (node (lf 61026184060943) (lf 783720898397323308) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 9076536752677232869390) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 5570207763) (lf 10201727000) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1062950674377408544) (lf 8389402717) (lf 8389402717)) (lf 3178821)) (node (node (lf 31338296188949) (lf 963886878154211412) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107765) (lf 936833944040112140) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 9076734923155465437220) (lf 7852564549) (lf 7852564549)) (lf 107213927612460)) (node (node (lf 15369412773) (lf 8265105198911463276568) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 1071947981182058534) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16309182643) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 138549404860446) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 105563585773596) (lf 15637733541) (lf 15637733541)) (node (lf 15772246155) (lf 1044943975603830854) (lf 15772246155) (lf 15772246155)) (lf 2023543)) (node (node (lf 86321394720907) (lf 13422362691) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953460911) (lf 1008900880974069804) (lf 12953460911) (lf 12953460911)) (node (lf 5839052823) (lf 8707691946493453205524) (lf 5839052823) (lf 5839052823)) (lf 3473693)) (node (node (lf 117108525670547) (lf 783720902826508332) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 138551351017536) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054863) (lf 140753863868448) (lf 6376054863) (lf 6376054863)) (lf 3359067)) (node (node (lf 85837127663781805736280084) (lf 900803493189894168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 936833944576983060) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 1044943972181000260) (lf 16040911015) (lf 16040911015)) (lf 138549405024380))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 954858784151683102) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 6789140486433576091660) (lf 130306155323533) (lf 130306155323533)) (lf 2072701)) (node (node (lf 7527046280383705464964) (lf 138549404860494) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1008901980485697582) (lf 1482805) (lf 1482805)) (node (lf 5839069209) (lf 8781388851895389683734) (lf 5839069209) (lf 5839069209)) (lf 3211559)) (node (node (lf 1237015) (lf 900818891184865332) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 13690847308) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564942032) (lf 8781442902787499622436) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244397)) (node (node (lf 35736342749213) (lf 98966247473176) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197728441) (lf 10402431008) (lf 141300197728441) (lf 141300197728441)) (lf 1071986469458493610) (lf 900803493190197272))) (node (node (node (lf 13356032135) (lf 11677319203) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 1008918473160097822) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 1071934784021987342) (lf 53331750395977) (lf 53331750395977)) (lf 140753999085790)) (node (node (lf 95667176464518) (lf 702645114417414168) (lf 95667176464518) (lf 95667176464518)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 1062940778772611104) (lf 1810635) (lf 1810635)) (lf 3211577)) (node (node (lf 118209782145159) (lf 109960827093064) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 1098968476817063972) (lf 1925315) (lf 1925315)) (lf 3539325)) (node (node (lf 1351843) (lf 8265042148516679974936) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 936838887815544859) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413527748780) (lf 878296495806578716))) (node (node (node (lf 1138699) (lf 864791194952532022) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 810742496161595436) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933445) (lf 738671705165398036) (lf 5704933445) (lf 5704933445)) (lf 3318163)) (node (node (lf 14161207443) (lf 783712106733486108) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 134148203773984) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 10268893333) (lf 14362476630) (lf 10268893333) (lf 10268893333)) (node (lf 12953559221) (lf 1098963530625744908) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 1153049058962374692) (lf 16443613413) (lf 16443613413)) (lf 105564056191040)) (node (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 936845489918836784) (lf 57729259987013) (lf 57729259987013)) (lf 8389566517) (lf 107213926793246)))) (node (node (node (node (lf 1089541) (lf 819749701120606252) (lf 1089541) (lf 1089541)) (node (lf 1515685) (lf 112160655638556) (lf 1515685) (lf 1515685)) (node (lf 59928551710733) (lf 1062963871671484496) (lf 59928551710733) (lf 59928551710733)) (lf 16577781975)) (node (node (lf 112710479093899) (lf 954875276826345539) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 9298113870836938735660) (lf 11879686289) (lf 11879686289)) (node (lf 999917328870719638) (lf 1153051256911921172) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408159)) (node (node (lf 117108525703317) (lf 918828891647868972) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543159) (lf 963880277192065096) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 7305658340891777351716) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 846763051944411276) (lf 10200793112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581247) (lf 747682760361295894) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1108015258624950340) (lf 1908841) (lf 1908841)) (lf 83567380250648))) (node (node (node (lf 2617434119) (lf 810743601377476654) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 900819985864507422) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9002749775282748817420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 114852565098911132447113276)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 117659421818926) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 747687700647411744) (lf 6510256153) (lf 6510256153)) (lf 3326247)) (node (node (lf 47832447000599) (lf 12080775220) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 9298122895628379537484) (lf 12953526425) (lf 12953526425)) (node (lf 827459) (lf 828752495953510436) (lf 827459) (lf 827459)) (lf 3342703)) (node (node (lf 53330676293663) (lf 8264961083723387158552) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151792) (lf 114354578259995) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13429720636300764741676) (lf 954846689523949592))) (node (node (node (lf 1253511) (lf 819754099167117364) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 963886874261880862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724066449) (lf 6493992582353198022670) (lf 114912724066449) (lf 114912724066449)) (lf 135255903944894)) (node (node (lf 11879456911) (lf 819738704729260056) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460757) (lf 112162266251316) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 1062946276330831904) (lf 1826971) (lf 1826971)) (lf 3506491)) (node (node (lf 7896026202252887867526) (lf 13422952520) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855787295240175770) (lf 698139315498287116) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 8560181053094384680996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 83572547936280)) (node (node (lf 1351717) (lf 7896125281440327368728) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1062939682415673380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1648378493358686254) (lf 864780749122306076))) (node (node (node (lf 9597722763) (lf 918841539252813888) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 1098959680723746836) (lf 7852433429) (lf 7852433429)) (lf 3547567)) (node (node (lf 46731190509587) (lf 1008892088102420508) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669491) (lf 900825483825446976) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305045) (lf 140750776483872) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 101165338640532) (lf 6346382606463792283672) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 747682759824424974) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 9076861025044543668262) (lf 7047274567) (lf 7047274567)) (lf 109964250185800)) (node (node (lf 10846928735012479320070) (lf 954848888546902044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416069) (lf 1098975076504469552) (lf 5436416069) (lf 5436416069)) (lf 139104664576181) (lf 100066497314846))))) (node (node (node (node (node (lf 1106053) (lf 116559171977246) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 7084333436405832597532) (lf 12282290311) (lf 12282290311)) (node (lf 14027399367) (lf 1062950677531951160) (lf 14027399367) (lf 14027399367)) (lf 134705544077493)) (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 134154714497172) (lf 6789140490831622602772) (lf 134154714497172) (lf 134154714497172)) (lf 3277077)) (node (node (lf 46732801187861) (lf 105562780467230) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 12885540928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 1099005860212703264) (lf 16980353237) (lf 16980353237)) (lf 3457357)) (node (node (lf 1269907) (lf 7526974227183351070744) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1044920335231418382) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 9003074054247129382960) (lf 7986798631) (lf 7986798631)) (lf 116557896908867))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 1044936280432230564) (lf 123155772080156) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 100344827939109294114947140) (lf 1108015261108060268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974953)) (node (node (lf 112710479126669) (lf 13690830915) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 8264961095818015064110) (lf 3691421747) (lf 3691421747)) (node (lf 6510272597) (lf 6125057705276382412822) (lf 6510272597) (lf 6510272597)) (lf 3211553)) (node (node (lf 117110136283269) (lf 918829991159496750) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 8265096218100487585864) (lf 4362543129) (lf 4362543129)) (node (lf 6510223393) (lf 9076545771971115532324) (lf 6510223393) (lf 6510223393)) (lf 3539297)) (node (node (lf 18144022421519) (lf 94568200896536) (lf 18144022421519) (lf 18144022421519)) (node (lf 35737953509409) (lf 1107970730551590934) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449976939) (lf 9076861061328427384936) (lf 7449976939) (lf 7449976939)) (lf 810737553325326360))) (node (node (node (lf 1368199) (lf 918829992434565166) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 1008911876090232862) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806735) (lf 6051198666989325418510) (lf 61028331806735) (lf 61028331806735)) (lf 1153060609204125884)) (node (node (lf 9961593105864873598982) (lf 1135024762163740739) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337364) (lf 8264961099116549947444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794649) (lf 936838887815544864) (lf 794649) (lf 794649)) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 900825488254632000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558540946620442) (lf 15033172046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 8781478931584518651940) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 10625756967207516225560) (lf 864774696573861912) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 614467) (lf 134148203479067) (lf 614467) (lf 614467)) (lf 139104127590573) (lf 10200834072))) (node (node (node (lf 1253509) (lf 954862087988478004) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 15033171998) (lf 26941189349415) (lf 26941189349415)) (node (lf 123159329702032) (lf 8560027918612425900046) (lf 123159329702032) (lf 123159329702032)) (lf 141304157438144)) (node (node (lf 1204243) (lf 954846693550620696) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 138550545711156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 101159633616928) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 31338296188951) (lf 1135019265948090444) (lf 31338296188951) (lf 31338296188951)) (node (lf 8389140541) (lf 828747552983023628) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 8707800041680603316260) (lf 7852630117) (lf 7852630117)) (lf 9664225310)) (node (node (lf 12148121765) (lf 7896161310237346398232) (lf 12148121765) (lf 12148121765)) (node (lf 963880284776317062) (lf 936839992360697894) (lf 963880284776317062) (lf 963880284776317062)) (lf 16577896691) (lf 1008895937198424092)))) (node (node (node (node (lf 1138823) (lf 123158389325854) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 129752774836292) (lf 5302231115) (lf 5302231115)) (lf 1103514964915290292)) (node (node (lf 9887652997285959254020) (lf 109962102161480) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702701) (lf 7822338316140471222316) (lf 11879702701) (lf 11879702701)) (node (lf 5839151127) (lf 8707601874500905631764) (lf 5839151127) (lf 5839151127)) (lf 3375389)) (node (node (lf 99516071190675) (lf 116557896908830) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 117660629778496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 140753326932000) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 33537319477269) (lf 9297861658262689251352) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592303) (lf 792718756500865044) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 9076861034940148318264) (lf 15638257863) (lf 15638257863)) (lf 1335440))) (node (node (node (lf 1351813) (lf 954857684640227372) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 11543085086) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 1062926485121400844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 958521)) (node (node (lf 112711552966797) (lf 116553870327875) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 794711) (lf 7305649325995941199894) (lf 794711) (lf 794711)) (lf 3309861)) (node (node (lf 7822230218758660702340) (lf 11678122030) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 9298122893429356281928) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564942032) (lf 7305703376888051138596) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309929)) (node (node (lf 86441664369572614550798350) (lf 7084360455804573614104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11806208975238779502624) (lf 101165472088096) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15906726059) (lf 864780748853870616))) (node (node (node (lf 13355835527) (lf 1008901980485435427) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 13422362654) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 792711602964267022) (lf 44535523156041) (lf 44535523156041)) (lf 17249001663)) (node (node (lf 79174434898054) (lf 1135030262339436640) (lf 79174434898054) (lf 79174434898054)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608356753915930) (lf 140748494503968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359031)) (node (node (lf 118207768879251) (lf 1008911879311720512) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548443) (lf 123159530176596) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 936838887815807012) (lf 1892547) (lf 1892547)) (lf 3441021)) (node (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 792723704772952100) (lf 1728707) (lf 1728707)) (lf 1135037413930598572) (lf 1134990677303123992))) (node (node (node (lf 1646737) (lf 12080144436) (lf 1646737) (lf 1646737)) (node (lf 25841409253391) (lf 95669054717996) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 1153011674090078222) (lf 16309215443) (lf 16309215443)) (lf 3227907)) (node (node (lf 10134659219) (lf 1134990678645768216) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 8265060179407863906358) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 1098979471933243424) (lf 6510321693) (lf 6510321693)) (lf 3195205)) (node (node (lf 2214797333) (lf 1008922874427998292) (lf 2214797333) (lf 2214797333)) (node (lf 4094009373) (lf 1044920335097200652) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 1153035864822644772) (lf 6778560549) (lf 6778560549)) (lf 95668451541038)) (node (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 828759098861748272) (lf 1646665) (lf 1646665)) (lf 1108019665060905138) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 783720904101576748) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 900805692616146972) (lf 1450151) (lf 1450151)) (node (lf 1053954476615417994) (lf 1062958374113345606) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986667575)) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702673) (lf 11543363628) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 9002839851673342902292) (lf 65426780905495) (lf 65426780905495)) (lf 3490077)) (node (node (lf 117110136283283) (lf 810742500590780460) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 918844280381472840) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054815) (lf 6494001601647080685604) (lf 6376054815) (lf 6376054815)) (lf 3391835)) (node (node (lf 85837127663781805736280076) (lf 954846689523646488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 1062934734143586324) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 140750776483908) (lf 16577781959) (lf 16577781959)) (lf 734172511369134104))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 1008901980485435422) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298815690) (lf 7305649320498383061004) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 14020088513050675347516)) (node (node (lf 7527046286980976582794) (lf 138546787237955) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864371) (lf 8265096203806836424750) (lf 64325255864371) (lf 64325255864371)) (node (lf 712729) (lf 9076536757075279380502) (lf 712729) (lf 712729)) (lf 3227943)) (node (node (lf 17044108140563) (lf 918833289694380084) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668560) (lf 9002803831672416895012) (lf 140752589668560) (lf 140752589668560)) (lf 3162479)) (node (node (lf 53328528793629) (lf 9297969744653746339864) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118384) (lf 8254947360) (lf 869299194305118384) (lf 869299194305118384)) (lf 1941613) (lf 900827138058944536))) (node (node (node (lf 10268844167) (lf 11678277678) (lf 10268844167) (lf 10268844167)) (node (lf 130303739076749) (lf 13690830878) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525640) (lf 1107963581577822222) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 140753999085758)) (node (node (lf 95667109314694) (lf 83572547633176) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859493557) (lf 9298059832039456702516) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810587) (lf 1071947978161569824) (lf 1810587) (lf 1810587)) (lf 3359035)) (node (node (lf 819738705199775878) (lf 954873081829687368) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466539) (lf 138553498501216) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1107975676206022692) (lf 1925283) (lf 1925283)) (lf 3383707)) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 936838892849070116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 783715955829489692))) (node (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 7822230229749414133804) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933397) (lf 792714901499150356) (lf 5704933397) (lf 5704933397)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 864776900026302492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8265105215404137693238) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 135247849619488) (lf 8389369933) (lf 8389369933)) (lf 3342661)) (node (node (lf 101715094462613) (lf 15033565280) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 698140415144149006) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 9003074047650059616292) (lf 15906676901) (lf 15906676901)) (lf 105562780491840)) (node (node (lf 1368103) (lf 783712100156686364) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1044931880975925296) (lf 5436416071) (lf 5436416071)) (lf 7852433461) (lf 95668450738206)))) (node (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 1908901) (lf 10469621788) (lf 1908901) (lf 1908901)) (node (lf 59928820162629) (lf 1071971070926241872) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943)) (node (node (lf 112711552835723) (lf 954875284275494988) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751766673) (lf 117659287601196) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 1153055654958497812) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440927)) (node (node (lf 117110136316053) (lf 94567664304172) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 1008916274136858696) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 7674593222366639472676) (lf 1827031) (lf 1827031)) (lf 3375457)) (node (node (lf 990878240020267148) (lf 1134990677302820888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 792718756635082774) (lf 12819292335) (lf 12819292335)) (node (lf 1621353597059760200) (lf 8560226107782356140102) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 107212584501272))) (node (node (node (lf 4764917767) (lf 819750800632234030) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131661) (lf 1008906378532012062) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 9002803818478277361676) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141304224719085)) (node (node (lf 43432789794827) (lf 14227767363) (lf 43432789794827) (lf 43432789794827)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 696393) (lf 792723697592205344) (lf 696393) (lf 696393)) (lf 3244331)) (node (node (lf 30238650327047) (lf 864791193677463606) (lf 30238650327047) (lf 30238650327047)) (node (lf 864792845495992472) (lf 123158993305676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 106994141370981130044981282) (lf 7305739405685070168100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 35736342732825) (lf 100065759117336) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119024) (lf 114359611818016) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104127639757) (lf 954870333587488792))) (node (node (node (lf 1646727) (lf 819754092724666420) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 14227767326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 6789140487533087719438) (lf 123709085556881) (lf 123709085556881)) (lf 17249050849)) (node (node (lf 14026940559) (lf 864774701003046936) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 12080234548) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1071953475719790624) (lf 1728715) (lf 1728715)) (lf 3522875)) (node (node (lf 963870386017198214) (lf 1135017066924834888) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548349) (lf 85221546655756) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 8781541981979301953572) (lf 1876069) (lf 1876069)) (lf 107212585435160)) (node (node (lf 10773348927599370608674) (lf 112160387203096) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 1071946881670430756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 864776894858919964))) (node (node (node (lf 11476770955) (lf 105558351306816) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8264961094718503436332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 1107966880112705556) (lf 64327135043605) (lf 64327135043605)) (lf 3178765)) (node (node (lf 29139004497941) (lf 10470162460) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 7896107289032050409536) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 1062963868517138464) (lf 15101305037) (lf 15101305037)) (lf 3293511)) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 792718756098211854) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 8707691961886615994416) (lf 7047274535) (lf 7047274535)) (lf 112159850332195)) (node (node (lf 10847144907794593103878) (lf 1008892084880654364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 1107982275759226928) (lf 57729796874309) (lf 57729796874309)) (lf 134706483601589) (lf 105564055535646))))))
set_option maxRecDepth 524288 in
private def p22155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26141a88349073226ec70f831905c226c24c2cd411a62331c1d389c3076e36dc1bc89850c2606346454e819ab623ae01f8d41078a086c68f81cf0b120bbc767820087a7356c10d83d2851b07fc14686c58d8a1aca1e9cd1f0b1201040e7802b1a82088c6988ed900e2168c0378d4f0c5618bc6b68d6f1ad60f4c0ff826b1d7d0f4e2f3858900820f1435a86bd0e8e1b84377870107be0f7425784a911d6239c1eb83d30c9a197c01384191ad2182c6458449024a3a046324ed99a8218ac3178d6d1ad616346e14ed7892a0f7a73bc399060e0d2c1db45858b0a3ac40e78e769dab169c2de4ed38a9e154400d4ed184ca0342187c3c505ee0c3c7618eb19d621bfa767c6bd092a1b8438083de9d9b147c32d4e778b0e39da765c5ab0ba13b261d1835c9c5316ac2f1417782ee38a2763c5e70c7e1822762c6910d393b0e0e7858904013b0613481fe9d7f19346b44ebd878a073c2c4820107be0bb424686229d77099406b4eb98dfe3ac40ff4585878a161424983de9d6f1cac2cf4eb585b204ba759c6230b2210c2758c71d0d753abe13581fe89470f0c2b6847907ad128625084d909453ab6235849e9d5711ec1eb4ea9892a274a187c585092e0f7a186c30d06a20c3a753c02b01b23a1a0a3c037034e051a724c1cd1c913a960e78e9e9d470e746f54ea18d6e1a163a086849d3f15fc01e82008d1b1cec34642eb809e0fa2173c2eb06960b9a74ec4fd1d37146c2984e99823a14242424e9786ce0d841b18a7c82bf13441d0865882b7057c008815a9a2b345466782c11901184e07781288c1b13f429845d58c26151430645d38baa150c2e946c18e7e1b0274ac5f50bee2c32182c3050602089a17fc5e70c150bf617f82fd06b93a4e2818e918a3a14c2747c39f060d3a362ad801a9d1703bc0ac41e1839a008412481e09d1303bc0974e8780fa02d208ac1151d053a1633185368a730ddc1ce83bc8a6f14e426885368dbf0d1c37586de8da71d0c3694e838a120ec20d1c18503453a0603e80b29cff06240c280b29cfb01f40674e7b83b208c400d4e7991ae23540db88ea9c9f36dc7274e7785e2080273ac39b076d39ce2c483dd878a0f72738c3c500820f7a2cac1d70b2a1572364c7410d9139be2cf81ff1cdb034c39546c58e8a1b12735ce5d0e2139a622289549ccf254447f81b5122539964bb8e6391fe06dc4894e6186ca0eb272fc3c307a939763a286f89cb7135c27184389cb32c0452781b913ad395e0e681e08cdb1bbc3368e558e5a167a729c27b0bc518de319836d0c6d39462c585a49c9f0cf40944e4d8786158c1ff83d49c971a0435645e98bd21392724c2bb0aca00940f14e478c0a191a722c0ef025502ee20784eb085102de05b80090175390e28284389c83147c31086589c7f060c1ca8139035938f60c18397018206ba715c38f1c5538ee30085fb0ab938e61b885bb0c7538de29483af1c6b1c8c39286e6899b0e7428e86630cb216441bd85010c9216ac09944318a3a38d2215c42b099a10c271ac6631c670e7432d447d830211f40ca43c18a161922099c6470c92179c2ba855c825b04b40058132877f0f041a483be8cd70014336866a9c6316c420b43ed80a60fb26f6c2911bd90fb61e584990b2e0fb2717c3a30cb91a262b281e08ceb19d43444e2d8b2e179c180862285630ac41ae4e2b86ce0eba714c0ef02b9389e23584e48e6f1cac3a2873697172e2c2724e258e3a1bd2355c7470d55388e2f386229c431014358c58f1c3519de33b86b0810b062404240838106033a1f3c3cb07cd386e1e583e8952b166c13e469b8a26146454a46799c361a6a2ccc6790d41083e10785950b32197270fc0ef02ad19ee281867a9c3b0e0c0d04e1b8eae1c7a091c123022a006a0d0c5090341386628284829c2f165c70ac3cb07d9384e70385289c230f2c2cd83ec9c0b06147024e0f83ae166c10746818e821a02385c7570e15383639d86868e6b1d0439a4e0b8bce1822704c7470ddd1c3e34887208cf319e43874e078e961c826fcc1851bf13816286837903450ee614a83b89c071bd438e86ae9c030ddc6f340af8a1a02ba6ffc6cb0e861a4a6fcc50f1bf137f637787470e5937ee0c480ce9bf30e1c0d14df78bea0db431c4df58d961d0c3a74d07845e09f2675c62d0c5e33aa677ccef0c62341a6f9c3b30ea537c604385b71bcd37be3a58de09bdb0ddc1db4de186d637826f5c3391b6937a60ec81db06b9379e117825e9bcb02f41424de3870a172c3254dc58c6637126f0c63309f617d431c4ddf9b9e0eb26eec6e50d231d3434843ab9b9e0eaa6edc1e706fa09626ecc4c316511df61e683cf09c91dee3be877b003502b605681ef04c1375e07c85f109093756117837d06b9374e0c084fb0329374631983230bea0eac31b8dcf8e961b926e6c327064626c26e5c37f02360ec26e4c1a3033e0dfc0974dc7854e0bea6e2c4fb0c71370e2b985a481ab1aa4069c7450d65003e069800f01a9116e22f845b12b91ba637183aa8cfb19f437446c38e7e1b0a6e0c0ef003536fe23584848e971d343a54dbd8dc636ee3ab869a9b73021c12f4db7866e36d61ba83b68d2f0df412d40af830a02bc33dc38303450ece33d86968343061408e81a0876306140d0434187660d041d84db3830213bc1b281c3032936c60c18513072206b26d7c411086d) (ReplayFast.packedGroup 6 0xc223a0c3f719891cee3188d728e3b01141f380750e3a086c39d87410e851d1604a801a8e8705cc4eb474180d61d0239dc71d04361c6a38ec0450e3a1d0c39d806b0e9a1d124c5c145190a311c641895b8b4616243abc2690e2d1d3603a852702e627544e889d30a6e1c8c22284930c9a31b23a2c3e71a5e0e9c03a852702e6275474289c28e771d0c38e8075008a0f9c4aa873b088a317429383a712b63a144a3473b862634bc1d38527128e1cec4ad474380ea01141f387148e77198c1df471d808a088c38e874300d61d1439d474793a22bf40df81c50642285c58f8ad30a060dfc0d1474580ea1d14391844518b61614293817318da275432685368e8b05cc4e8473b87ce1cea3a1c04507ce01d43a0c73b12aa111439fc63118cd1cee3188d5c8e53255439d8445188e1ca4615473b986e3224394c527031a256c47c87258a06067a391c445088631a238ec2230e37011438cc3e70e1201d2062c0c51d4207fa38bc7011ade07fa38ac3fd07ee3532002ce0d00091c4e4e6899b036a262a384c40307ee3572383c59b05e51c162c782f288fb13bc23e453b808214ea37fc1851b911bf62bf8e6e8df3160437e46f589921be2107c1d7041d1bce6758cee861f01041874689839a1a22377c6331c71133626684308177114405d4195830206520d4c183035106be0c181ae8c7b18cc31e41df839a077a0f2c1cd03c9078e0e681e2832f06040cb4199830206620c9c18103250f661e183d88363060c0d841ad830606b20d5c183035507f60e781fc87bf0f141ef41ff839e07fa375c6331bed18e6319863887c30f141f0463b8c6618ea370c4011dd11a8e37586a28d331bac34c46878e4a1a1a36ec7250e451b6e39287088bb31c742ec46d98e3a1bfa341c71d0d051b3e39f87068d971d0c365467b8e9a19ea338c74d0ce11afe3a687048d171d5c34546bd8eae1b3a116c74104591ace3a087128cd31d14334453f8e5214fa267c71b099d1a2e38a84ce8d0f1c64267467b8e2e133a1a3c6dd068d19ce36d83468ce31b641a3422d8d7e08b2002c671000919be33780048cd319a400245d98ce600122d1c589008211141ee44a3830a168a248c0411d850bae1e582ea83c315ac0f0448f808239ca20bc3cd1c610fae28c8e3c87af0e6c6f643d5830a19ea07bc18701ed08e60ec823887a70f3420b42f5837a36c20cec1850339067e0c2819e834b06140d241f583aa07d2179c3cb07d50ace0ed82b284c70dcc6e2425d874239020c7c0551c1d051e2858de2828b00ec0208c5a81a30d5c1a9830880eb01d46ad8bd700823b6468f40cf88d6126a03ac07507a618c4313862d1a8235b46b584991c5901ee0778eb480eb01d4757407984ba0d341314075843232c41ea8cb11a3e0f4c2bf81cf1d960fbc6a7856300ea3b6c74f40759962347c757807518ca0f4c01e8ecb07de15fc0e782f71ada3b8c698826903fe1af437085d880eb00f45eb83d31d96353c2b183ef0afe012403a80791916073c2cf872d0e561d1c3a286ef0d6607fc132807b00de034203dc02d07a6158c1e1801500fa30e401183d7094611cc75a8d6a80f33b2c6a783d307de3ba437a871d0e5e158c2bf859e80eb0f4c01e8bd71d96353c1e183ef0092073c5ec8bd502f601b46458cc701d211ec77480270dda1bcc3a2873b0cd21a2c3438005021201d40c8818f00f2033c6324079807a069c0a3807b00f20514248848f05e60bd426783471dc21c62755c4011d553b2e01e8bd70092386c1e985971d953ba60138eaa9dcf0124772c5931c353b8e1e9863104423502770c7250db93b7e15a812e9adf1b8435e4d6985da12340ae4bd787a6356c7578ed91a3e0fec3138d6d1ade0f4c3268d690a760884698453b839e15f41358e6f03fe14ec5eb4edd81ba033a737c1cf04d639ba76dce6d0b3d3b6610c8eae8cd719ac37d4ed78c7e182a755c3c30ac63aaa76acddd07513b1e1e28ed69d730f0c1eb4201839e080239ec5630b3d1bf60e786fd04e23ae2398c5751d8d176639e873107a635bc3268d690af61764767c53b0b3d3b2e3138d6c9d5f0f4c3188d409d4b073c7574e818afe359a6b2c5630af6167a1f4c7450d663a921e9cd651d02163c1e583d307de0fa2760c58f07de386a75fc50509090fa602483e88e671d1c39947398e821ce275ec2470ad2109476a4e819ab60f4c1f98d4e851b073c14648eb8a3a14d236bc7570dae0d1a1e9c3d300920f4c6b2822511d5359e0e78ec097af1af4370873d0bb123ae6ad804511d632c24d8c2ed02b526162b88eca8dfb160422483dc89a7154c2f143d39aca0f4c245c3cb0b1e10241f44487890e134c2454585808216121e9cd65044a0f4a1eac169198d0f4e6a083d507a51be62c48041078a0c7c25b8ec31d620f7a1eac173198d0f4e1ea83d28adb0f7406286850df90f562af8d410436088c68f8d311db21684038806f1a9e1d7c3ad85690ada18ac6b38d6b1ada179c2ae85ab0b5e35a413588db074609f21e9cd5b07a63a041ea8cb08b4714240cf43d5987235041e2821b0446347c02089850b42168c6a7862f0c5635ac6b78d6d0bce0f5437a86ed0e3a1d1435d86f91d790f5601183d507ae10942398ec71acd26166988c391a822f5c4c288e102ea322c663818d074e23e44a38379033926166988d4100c601ac66383a71386)) (q (ReplayFast.packedGroup 6 0xfbc0bb82f318b63174631862718da31bc326853b18d10bce03a8091038e089c0bb807100de0fbc35b82f31a2e3474222845907db131c25788e885e701c41f780750c4e0bcc0ad430f807234bc69d86f90c9a34d2182c0391ac2256c69c42f385da0c146b084450e9905de02f83ef05e605dc62486270c5a31b47168c6a85e7329c313862d1a4e38b4692421785e630d20bbc57f0072189c31682170ac6167c396872b1c12034c3708c35040232140bb8ca8842f32b46ab8e2d1aa9071e048805f07de01d411081c7042e319c6908d43061e0fb46ae430f888a319210bc221042e071c048830f044218c468c430f806e08841f786310b4634fc18786f91a92351c3268d4a8b47017c1f6ce170e75071e11081c70d09085e3188c5e838f088404883ef00ea071c6598ca7195615fc1f68caf088a1d342ed82170c9a32e21f6c22100be385c64441c784420244038806f07de01d41f681c71aba34846a184450e9a0c7c47241c780ea168c68e8d1b088a00ec2be81c707b9168e35285a2838f39740e345a3807201d42d189b10401168e35d80d30db21cac2d1871087db08841f6873a8e0f354400a80ef01ea323423d88e70906141428480b28de3111c70a85931a45071e395873c82cf111c70a85931ae1030e176815c8123024437881c701861c1c624821918be312c0b389d68e0f030c10d80910de2071c0618739008e1c1c10c87090e3234fa39fc02315f91ce610c8d1e8187071c378809101861cfc39c822518b6312462f82ef18ba312c0b383a7137639dc4e1470980ea111438489d08e7f1bc403a8091038e030c39c8c47044a1cfc2228ceb0e82089468c8b1f02ce27423a0c03b142e3194695473f844a311c69f8caf0e3333140d387188e73088c0614709963a04ec52540c38186024462481c70de2312c1f38c6302d23aa462440c387ce071c3788091018601d4384844513151c2603a86b7006e2b4c0d3898b13a2089c526813d0e9a28f469083310afa290c1ee81c517b11ade657844519dd030e1f381c70de202440618074851b0bb43a640c384421adc146870901c2030c2228d3f198a1c660b3899481872654526813d018634640b38cbc81871d340618077186d1c2673487188d6f08846578ca1195611144aa80e105421d1a2edccb3194e32d401c827103fe1adc06987390e563b3c2ed46a58afe16246ae40c584d203120e3c0750d4a071c5eb46a5808e1c1c10d8708838f071c03a83e7196d071e03a809107ce2f4c4e987410e7e331c1fb83a7034e059c01b8c831a3a071c17782690d4a034c0fe473f80ea088c3844719995e1cfc66246f187ce1bc463180911892125438c806b12b133ae01d8ceb194d347e655863119651bc61f38719012201ac3784cef994e00e46578ceb942e32a2378c07519de1cfc3788cc48e7f069c48446858e7e317a146c28d0d0a0bbc6754cef9cd232ba675c7150d0a15fc01c82010d761b642d18caf034e3312632c2ef0e992f5e63280490e0a2f5a663c3f71a5d33064a2814312e924e649c8323129532de11287089963120c26f84389917136c29846f1888a125458e46b38d661bc2644ccb3195618a465b4c879aba18c469f4c838a4e3312615c447088a357a1f3c04907cd1cee39d8d490c4e350a38cc0750e3230ac6238c6587ee318a623c0490e0930ae02e8719012201ac03a870513a61d040d3891297a70fdc69f49d387ee32ba38cc0750e32012438447298826021238ecbd309c91c6e1ab83108e2b32cc0d38cc88d0b329c0d38cbc851b32ac0d38cc0842f0bbc1788cb68123011410b800b02b21a1402280910e0a085c016802b051a01d2342c04501221c1438a8074851b01844aa8729189611146624091842e00ac00e804500ea0a34342809118ce318c6158c610afa19ac57e40918d0a01d402282170056002c033815d051a018c0168e69003a357461b8d4d191201dc2108afd11c21bc4340809101fe24d419682a905c234fc1ba8327128d1a1602283e68cd737f439e42f39cda1cf2146c3e70e11030e01c80c30d0a1adc10084910afe357210bc04500ea1c741f382170446086c1128d2b1a32317c69f8039088a285c1f88d3c842f011403a871d07ce1c6c1798217051a19ac10c8c5f088a34fa335c3e700ea262c2228c4b00ea19ac4eb498b9aba318c68e8d2f0afe30d4069872b0e231cf46a6428d808a0f9c1798217051a086462f8d431a7e00ec2be83dd1cba1cac39e8d3c851b0f9c569828d07ce2b4c4e8866b82de3a2c4c5428d9aba318c68e8d2f0afe00e41348459018e06f414642f382f2317c69f84450cd5085e02283e70442085c62f8d3f1a3211143a682ed0cd601cc0ae80e701de0bca335c06b12a905de1768176891f12bc26389d288b31164631866b18b5116622c871101a639746238d5d091e3482623cc351a3a05142be83dc986b00e4740466b97b2123a179c221042e038414b8c5f190e346461a81cf007201dc00f8c471a8e0bcc69f83c50cd6123a179c59305e5311e1388aae987315f41ee8bd99cd611625ebc40318cd031e01c826903fe3a84063474d891e3ac4248471d80ea1c743a64bd58ae216923a6c74d008a0f9c6258741198a111458fc22304362b4a57ec4211c992b4e6258cc5197a32fc01d8a178b1209a438bc717091d1cee315873a8e9b18c46644743873e) (q (ReplayFast.packedGroup 6 0x32ec012858500f603646398d0d034e01bc4ca407b889a36740ee8d89188601e421d82430842268a01ecd9d004a16146c48045007a01ec62180d901c631cc6868da507fa149c0738d8f074e05cc09b86a70daa030c0c581c9193605d40a541c9805215bc0fe82bb0dee19dc0f1414b8c26387c15a82ed065104de014856f1c121aac0fe8eb903c6326c23982b5026e3a22073cd9d1b4a0ff407382191af9039e2c28d89042e08946d340c3874e05cc0e4407b8b0a362401e8045005215bc01282431cae1ab435786811c4a17740fe8eb91cbe326c239842102ea39146d2818b01be023c03b8c72807b018c012c5851b12039c6d187231af2009400e802d0056367464d8c4307e611ec1218714804b039c6d1866b007a039c6d187231af200942b78d9c804b01ec6d38d79004a052c6ce80ef0052326c0fe86f70cee078c15d8706804b01ec6d38d79056a030c0ba8c9b004a078c3578e251b3a07f623d8eb8818701142c28d8900e6086c2058d7d1b4a3674020858905e600a463981e301861aa20a5c04503fa1ad437d8d9d0052052c37b867703c604dc10d8d7d008216242488d6907bd04de0ba8179026d07f67048d9d029700a475c847308f6326c0ba812e826f363c15d8c9a80f735e409b807b0ac104de2c28d89003a00b40158d9d1936310c23d8243029501ee0bc83fb0afa18b46d58d9d026e11cc23d807b193504de01485650cda3ae2061ce5d018612341ef40e7807a01142c28d8901ce0074017802d005636746bc8c9b188611ec1218137048607f40a5c4010e2904de1f7871481cf00f40738c73079601140a58d7d026e0fbc20484071b3a369c6d285630afe167c063872d1886382403e85a10dc235e464d81d51b8107f63588da6829701142cd8e1b0432363c20485da81cf00f405e81370812369c24a80e6826f011403981791b1e176c02286b0807b16146c48cbb026e310c015803d18e600dc2068da30092161c6d3840904361c140398d7d091a058c11282691b1e0bbc0fe86b90d1a1adc0a545878b0e15fc073c0e71af9161e2068da3009232ec01e8c73006e04dc621802b0b0a36240738d7d04d207fc35a8e09092a01cc6ce86e10b3912561f78586881b32ec01e8c73081a00dc2c28d890b121d5c24a83df0cd70fcc6ce40e78432158201ec137188632ec073803d081b35f410c821b0cd500f61f787231af200f46d184091b3a369c0a4c57f0b4100f601e807d008612542c483df0e0235bc20640e7997604dc62187231af2010c2c28d8901ce363c10c82251afa369c01e85650292368c25083fb0d0b12544ac41498e2e1bf434240e7808600ac039816300fa32ec318862f1b4e36ac10d85731afa00f417786f10d721a342d2854f0aa2163c00d8da301ce12540a446f19da207f209bc13718e61bc438c8723843a087c33547198086021c2c28d891af201e4121891b0e2f17746ce47158ade395c7018eb88de301c41f78cbb0b0a36243788d7d0e2a363c10e82251af2369c01082430aca15fc35286888e2b0c4c0b582ef061a2372378c0870b0a362410c82131b1e35e403c816b0486236209bc6f100e21bc403b8cbb006e04dc6d184a1092a23a4388c1691a1904de0438409080e36746d38da508760f0c01184210e7e1dfc48588e30dda04dc334470992b2238409d89088e0f08946c746f1997634340d389090b0a362465d8d0d034e1bc46bc821f1b3a10046d346f1810e0774121807912011ade0d38d0c8d671594352c6ab1ca91a167728da88cd715846d3459d8b3a326a2eec4011b4e0ff41f98da51c42368a2edc6311b4d161611185851b4d168e08d837f0a1a0ec22d0c0290aca167c3968e090d56397c72b841904763a9a2cec63102f6363a2c3cd9d18e6085c6c48585844215863188d8e888300a475c81e308e63b7a10bc57f042d10ee21d84d50881030e06984d909220054061453b8b12010413584430e2d13662c4804101a6103676881fe818f19ac39f403f807e3b1a048c091018e086c10c868480ff09442d7807e87db08dc2ae4091812201c403780c7081a00ec03a844507de0fb461c821b043201bc0388cc91a8605cc47244598b6601fe03f8238881b031c22c840d0436357222cc0c70b3a103410c8c86881b031c0238e1087d3131c187c4af13dd0c162c58e28851b1acc39f41c78c1a1364241417787420d720b3c2d9090103d6345868e818f02441f7807500de031c20482230b42089407a8c5b1a3a11144b540f580ea03d462f8c630c5e18ac6358c6d18de179c32686230e460a3207ac07501ea09a41798d3f0c560c146b1864d0c9e30ac141892881eb34bc6958585061e0c12063c09100be01c4037806907de01d40e3817718ce348469982f31aba059c07a83e91a420bcc6ae81670e2a031a07ac0f507d3160c2c38d711ae619346ba40f58072031403b81591d1630ec07a87070986131c25b896d12e613f424142f38072256a0bbc1c7012205dc1798c5b18ba00f41f78c610c4e158c6368c6f0dfa193463442f380ea02440e3822702ee0bcc206809085e7017c1f782f31a2e1bc468d86271a4e34a43268d230af609b42ee87370e790bce2bf86270c5a0bcc61a80d30e561cf42cf8d571aaa35642af85610b2e388c2f38d53065a3b5a179c57f1a5a34e469b873d0b2e388c39582ed07d105de0e382270122) (ReplayFast.packedGroup 6 0x305c0118589008205fc5ee82430ade395c1ee86a882ff05fc10f8c2087bb034c6b381ff1d762e220bfcbeb0796305c0208589181e008c5ac835b02fe06141aa83f50ac618a471286d91d72397c39f83dd07be13c420d84690a2a19ec386844b017a09a413d87d9011a2062314c0410b12062435d872f186a07fc0d38b8904ca307410ac0df019908460c3818903ae006c6568b7119662f741088215180e30843148c290c9a309a659c243195f32bc10d8c20995f1db41e58c17181e0fd40378822995b32ac1228838995732ac12388389957084c5b04ca9830e062440c88170035329e1228b609943141c1c08e46993702340cb4c8d897625c2645c575090132262768ddf0c7516c62d884e4990f07640eb827a990b13bc37842df85be31ca50bc4eb142d320e2fe86030ab915362a685410c1d1c3e387852898c723dc0db89068593374412182c891d30e1c323466b8cd639643358a4f18c623a2525c50f1495316e2878c5a91d323a45804c738af207d262fc50f18bd0a0e28f865884ff0a0c1a9827e98d304742514bd986fe2f62631c66b149e318c63446fd881e1bf2637c203061931a650c8e9300d631a2185c62106152b16191831d158931b628e8c6b8a0614ca634c45b08c5319e08e848288eb11d43454c658746196a631c1b5160131862818dca98bf046c62d4c5d814e37e262dc3870761312e22f8e909893029c0cf4a3d8bea16ec5268dd10e921d3c36b86cb147930ee1ce866318751c1e33187228cd7293c383866a988f13b43754c2b86f60e7433083bc8e0f30ac331870712b930ae5988c47067a30ac4ae4c47836e0de450c4c438a06198c61c4c3b86ea0ce41dd430b82a60c2a61cc51d0a6530de1ce8661077530ae15089d097b3046c0ce473781f21cda569c39b15a519ce1b786730bf21a643aa8a4c8b3f17ac2cf4bd386ea0eea335ca4f17a619ac4eb4bd3949e2f4c4ae8bd78a060394475c66311d52f4e59881bb13ad2cd66fa82c4848313f41204b1f86f23a0a58ec34d06920d2c101827d0c9a0c2257ec0a71c092b4e14c8dea949b16ec27b863c94970e1c32446ef89ee1bba521c387034128f61a2823d058928763678a17881e10b22ecc51b0a6914fe2ec853e93a71d54199474d8bea1d324e8c39d076d239628083850a3a197c1d086490cb2196c2e088e49387117c27f85309343028c4d049bb845e0a4c1d182809363079c17049a1812e006a4cac4130871262e343875292e70a9c2fc86d292db373c31d495b8a02256a36dc6db084d256e28e89598cbe14ca3a6c2a70da70db43a6469f8da61a7a4aac51d0e091d5e1c1875691d306f459848e58b2204ca46ec65f0a6d11b623680f68eff1d2c31c47578a061ae23a6c2c70d961d3c31c474786e613ec2db863a8e83079c171473b88d6127239cc0a51bf11cde2f882e48e47039429b4719991610f2026c04d0035134e1bb84d28e2f02a412f471189e61baa2ccc59908951b361bd86cc81cb0394380c377053e134a378c0ff03291b566fa82c68ccb11ac24044d3873a198c1de40e58cc60392218c4f30be618e2199c5f304c50396072837506661b34332843109fa09041ce851d0cb23acc2c884d28d6f04941d8466581ca0dd4230866506721ada332c39d0775039622f80e50a0219941bd86470c9215d42e885550aae1332366c29907360ef2336c39b0501090628d853281cb1c0422f8461089a147433180e504822c8459a8a1f0cda2b7c5a485bb0d9a1c145a146cd87a219cc378842a8ce70da4278808d020e0662120c0e50cc61474380833308be1b545788a1d15ba2d04153818106de13ec18c86330bea1c4436686cb07661d3c31e871703320904339839514ad1c5e0838705166d1c461b782c701fe277c383c33d05420efa36ac0e50e020ccc226840f0daa0da43838afb141e13dc2dd85f5011a10b436d863c8dab103c5058ae709f21b52383c40f01ca1474331870108c211341b48707166628a427c808d05420efc19e89f501fe066434a86cf08520f443828b5081cb198c1ce850306f2068c07283bc8e0f16ec27b8369054e147433183190bea18f43a787510d961b3c163842d084e03e4043808d0e4a28641e88a210e0b13f4299470188c2198c544851d0a6613f425f8a9a8dfb10b4378c6cf0d290cce15084610cc60cca36dc6db0ea50cce1df83330a3a14cc27e86b68dc30f4c27246d58b761bbc04687510d9e10b235cc0a503451ade35b89d7097e27aa35bc4c91bb11a9e1cc832b1b691a36101827a8cdb2a5c59a808d143d19ae0d98a188c27140c0d140e78ade039a2eec8e511b6030446b45db809637022cfc0f1056515862b0835c809f013c772459d8a9a134a220c56f0881163e4f1845113e5161e2b280e68b0b020420b457f8dca0eb22bdc6c9051515862d982388aa7154c2a1860e89b315942bd86a501cd12562b78e5f1cae106411d8e868877160c75243298b1e0ca2206c4110b690ca620282ea834f0fe42cf41698cfe024a0a7c077031a023a0a5c3f105e5031622480c4826f010c06c807d09b1039e01082431cad009e01382bb03c5030e1be8de680f7047c6df403d829e03da012c0250e4635e2012c02500d600f465d80c31b4a1c4403d40c3807a32ec6ce81dd004a16146c480e3188601e4686824302d201bc02c85dd134101ee6ce83fd007a)))) (q (q (ReplayFast.packedGroup 6 0x6cc3d1447f830a1fc43e981b30f4111ee12c85d088f3087c0378c1b07ea19aa22bcdfb17ce2db400e835b030e0d3c1aa818904f62e1413487710ede006c017825900ea090c48a442596d6110c5b9441f8886115a202ce5b13090f7e3358b5e87b309f441342eb925e254414489208127392c04942df8ae2394201ac03505bd0a2e1ad83550312035c54a82ea824f16ac2ca401d803a2fdc093863117dd059e0c287990f3e06d43d94127803a2fdc09383d9175a01c43354127803a2fdc0c3812702ae0c041454127973e049c0c384d709c206245f88167171e120c23d81650f7e1eec00d4167830e061426b84e10256059c09443d988022fc2093c01d17ee023c26b84e10c4e2ffc3168bfd180215d42f3863f0e62182c09384828517189c5ff41e18a9617420b0c1ef04b103360c381890ab23a3200ecb65011e138c0c384d7031200740b0801b17e203345fa843908422fc42aa857109ae138460085cd0c7e2ff42408479113d03360c48187003a058400d8bf107962fcc1f9840b0199073621c85d082c32d940ea8bcf00420d3c1ad82590aae0074013808f0ae22f542e884191cb60fbc0ea8bcf080a2fc45f9856f02c21bb472f417f901a06d4442416183ae2f840208589030e034c72e803f07be2e7c246816105da1242013c18703123b4a00ecbf1003a023c2b8835b069e05fc2d5802f005a09645e78b8f0ba215bc23d841907b21bdc33b8225004e2fba0bfcbf109ae13840168b8f090611ec0bf821b17f60d6c1aa8be104fa08545bf827100c624aa0bfcbf1005a00bc5b28bf51cb610845e78b8f069e0d64031822517de0b8415d8936819b19ac5d6408f811e2fc40478b6517f205fc0668249005e2f3a066c4d709c610fc0478b6517f210940bf834f06b6097c0c28a05005a2e3c0c68bac811f05fc00e834f06b6097c27184d7019a2dc421f8c0f005e00b44168bdd172e0784047806501f6307420584f1184103ee210891c811f305c0478b8907ba307421083f11509023e60b802f17ba15bc0e6802d172e0f0c00e818500ee00ec5e2818d11e6023c030867f0d0625f433486af01f607920f0c0cd069e0d6c12f817f181e00bc41684d709c610fc5b881e11dca0194203891d084230720f0c0cd02fe00bc5ee882d181e2dc461280e703c21ab4364828b18420ffc60e870d07ba2e22145c0cd02fe00bc5ee8b71184a3b040f0c4d9184210240a7c66b178903360bf834f06b6097c27184d7019a0a2c123843f029e01940f085a708fe102c2038c0d0af630220f0c247084a24720a7c4e109ae00b424184e3087e0a2c123814f084a2a3c23d85bd1dca2e4a0a7c4e109ae00b42418247003a169c5c8814f083e2a14547891d098201844d1414f848e0784356868108c6037c5c0814f176915ee2b5857d07f615ea314c077012516f627184d707e610fc542457b8d4a07822b4cbb907ea2f0a145c01d09c6135c017802d087e2da44168b6116ba13c45b7828b0ad2107c5ae8b6909ae1384241847b151d15a62c5840b1b850a2e5ae8b6116d20d3c26b835909c22dd41748489051513c634486af1c4a3aaa23fc41f12390a2e23f82c114ed03361ad80cd04ca05fc1a7825f003a15ec145802f16d220b45b0856909e10a2e123828b0d8e1ccc3558ebd03c2169e0178bd08af7138c26b8b73048e10fc608842500c62472278ce570af61ab2066c34f06b6097c0bf84f10c5220b40668b610ad6169c00e8e570d5a1cd436485bd083e08543868b5a842b062410a40cd89ae138c0bf843f069e0d6c12f84f10c52169c4168189019a15ac0f086ad0e6a1b2475e85bd083e1c3410a8b808e1b09b414540cd83122f442128a6b04da018c0668b7a8c5320b45ef856b16e607843578e2516e60074271818509ae10fc6088425140a0f640168067173204044d144f1805e05fe1a7835b04be061c1aa818902fe13c40ea81dd1032006c3868629048e32ac5b98b6304fa09ac42c462989ae138c21f835b030a0d545b88c25042609f45f5826b109202343ec44f182fe0d3c1ad825f030e0d540c48825107220b4278827d03ae18a2278c82d030e062465484f1184a09ac5f581d7195e006a278cca90312035c0c381891052075c278801a905b20b46538b709073138c26b843e905b090c1238bdc905320a4136826917d920a627184dd09ae13845be826b1715209e0c480d6904b0d3c1ad825f09c6135c5fc882516c905fe1a7835b04be138c26b817f17f22d9440c8825887e2f3c1248423084a2fc240ccb6517f2138c0c384d70312075400d843f17e20f2c2128bf30f062064411c06f111920661fa821f17ed08465f18269170105fe0bf834f06b6097c10884e3030e135c0c4870d048a091c5b081d5003610fc40c841f115120661ee85550a9e1cbe1ad83551ca51c361a7835b04be061c0c488350c5320e400d451587220eb2211c18703122094413801a883f1454211841f16d114565b684251815106e6fd8187030a06241ee841b0c52006c41688270fea1f54411806b089e14543d14629830a20a43f887d3104a2084035844f0f4214560d98bbe89e320b441387f501822e042128b5a8837061c0c4841b003601bc3b6441b80de1daa1eec0df1bf505fe0c3818916e205fc00d81d517ba090c1a7835b04be20d20bfc34f06b6097c1088beb16e2175c0c483cb181e) (q (ReplayFast.packedGroup 6 0x1d8c3b481b50ef1008e07d808f00ca00740c281a7004619ac0b38215048600ec062802d00ce2e340c6816f11a90316335801d0486023c0138e1b060a0fd45ea8bda8077090c06f806316f6009c70d8077060a0fd401d8bdb04360b7c5e68bdf0b12031210ac187030a062423f8187030a06243b5890111e61db400d81b300ce23620b3c01d083201945e883d907ba00841ad8355170218a434186af0b0e303410d827b17c609a40b34023976a007403280fb034e10640118ba90486039c35686810c520852145cba9176a0736014856f039a039a10ac3dd16f1069e5af866b05160d64032866b051608545ad808f003a0d3c1aa8063004e38a470d8b73034e2dac136822508922d9c1db83a715510a2e1ad835507f20a0413e828b07bd0fe6032835b06aa0f74772827b07bf086c0d3435980ca00741a78355042a2d6c1ac826916c608641db82ea86b3061c0c281890ee223d4481876f0366006c03388da851b318c4a741a796d22dbc1fa8b6a81f703ec032806308c505160d384010289069e60483fb181905161f98c1481f7061c0c480fb0a8e152400d40fb811e0d6c0c3834f031203ec00d8555028a087c23d41458312061c07d801b0aaa023c2e88189030e03ec00d83cb004e023c032801d06b60d3c1aa823b04b2084c0a2828d18122f8c0d3827d182208541358359170105161ad8355028a0f2c60a8be906b60d5413e8c23042a09ac5c3835988922132146c3cb06b60d54146827d042a20a442283f517ca2e0c60c8c350d8a1c32146c027034f0d6c1aa814587ba09ec71440fb811e0d6c1a781d50aae11ea063c569176901960a281d7018e023c03285ab09c6135c21c801d06b6061c1a781890432084c12c840501f6006c2a385d081f701d4602834f06b200b40318b9505c20aec48b40c789c6135c0a281d7087200741ad8187069e06141ac8189034e086c10c821304b2031c1e5801b005a018c034806705c2156407d83ff07b22e4447988d901fe245a07dcc0d17b6090c07d40c7818e30345ed8c150842008c121856f1cae0fc40e6ce031cbd031e27184dd09ae13840e6828d0e7e031c37b857d0cee161c38e428d98122f442be81e38d66161a0e6c3f907fe30220d3c14503ae2da410d821904262dbc5b38b6107fe069c03483de834f00a42b183ff030e06140c4801b07962dac2be81a70e5a38243558eb903c6392423982b502622d72032c145003a061c0c281cd0432084c20f806516c22dbc5b98b6916ce00a42b283ff1aca1cb470486ab1d72078c7248473056a2d74016813080cb00740a281cd0426107c1a7835b04b2138c26b84390846109403283d9060a0ffc146406589c600740a284d703ae10e40e6834f06b6084c12c841f0846023c20d806300ca247a212cc1517b6308c606844304861084546442383ae061c0c483cb0b36006c0348e1a883f2db46058c1f183601d420084d880cb109420f842101f6019454283f107fe305220fcc090886304220dc1870312006c2a385550ba10a36121842117b62f7c146841e880b2db4121807487b313045b441cd843605160e6814507b1084629d8b5e82cf108c6544145839a37ec0e6801d02ce0d3c1ad8259028a138c26b843904220c14037804e860b138c26e84d709c22dac121871c8423018c20d41cd86b6059c22b801d011e0d5413d8405039a20a4182844f08f2161c3578e250e7e084223ccb8704d22fa2227cbcd04d22dea0e6c40506aa0d6c13d834f02ce09640c281cd102e1f5c0468e5b108d073622b835506b609ec0a284e3030e135c0c4843908f2073400d442380c62452202c35506b609ec0a28457003a2dac5b18b5b04d20f2c0c38189039a009c00d8e1b00de1dba0e6c4e309ae10e403189271252113c0348924828b115c00e835b030e0d540c481cd080a09ec0a28b6316b61114134884b1252018c00d414586aa0d6c202827b09c607341a7816704b2115c00e84d70a9610e42788421084605141218a8500ca03ea0a2cbcd028a2dec2c4844500ee09a42b64423830e062400d84231132090c2228b7a8a970fc4278cbd117022f8c121844504d229b2202c1cd069e0d6c0b3825908ae007404784e309ae13c41ec84050872152c1fc83f11819152e0c2854b00d2018c2acc95311f2023448d454b830e062400d854b00de37ea2a5c66b104214ee1218ba8880b023c1a7835b02ce096420243d986b60d541ec44f196c6396c5b48589008206241f8853b16e626145b7873d0e56034c75d81fe839b0d3c1ad816704b2023c27184d70a8e15540e644c184862f420b3c457003a023c271835b030e0d5426b818903aa00bc21c8027003611e40b3827b098213c4714882889e321244268421088a2e02260cb6316b6124622282691099059e22b8189030e138c26b843903aa00bc00d8479003a059c5b483f11bf62d7c335806d16be061426e84d70a62149c3e287e90366203a0b3c189030e0754017801b092237ec10e8bb5069e06141aa83b718060e9c40087e100d606cc0b3449188420fc4411878288f30f2c1a7818506aa2dac60484210fc620145dc818d036606d45c987b910fa05ec1db4457830e062423c8c130796115c0ea802f0035115e22b8491177d11e622b8bbf092211e4605449196da00741ad8187069e06140c4825900ea090c23fc06300d611fc00d87f50faa) (ReplayFast.packedGroup 6 0x7f61bc81a0831b143c474418989f2326a0bcc4f91daa326a0b7c4f9075a377464d415d86e613ec348874b032a1cdc131414b84063a3a07dc0a517b103760538c68819b0dfc0d0400580ee007c00240c78a2e04ec0d640b3853e0ef2048c0bd035d01a61cf868c809b09f4140807d0099017e1b3843080bb13ec0cb40558a1a068a01fc5cb078100ee28c86590caa0e2c2eb8599035d00be70486ab0881009e02280ef02ea0572011c18703120632003c023000e010c0634007804600fc017805907de001c00e802701ba386c01d8c1307fa302201dc3f307ee302a017c023000e00fc0c384dd09ae062402c801d01ba14c4037866b16f22efc017801b0796224c0b78256805f19ac5d68b7906aa075c643884304d22eaa011c007007e061c0c4802f003a037401181d700360f2c10d803a804700bc00e8e7d005e0074003803f042a008c1f780fb03120d6c0c3835504f60154227876f0ee2006a02ac02307de00fc003802f003a03740c4818700aa0f2c3c7801a805f017c011c4dd09c2008c00e8049008a1274017805d17e62e7c0a2868480bb008c00e8355008e0d6c021827b00d200bc02484dd09c2011424e8145012201743844091973a09a45bb4069809213742708045093a2494496805d096a236a017c023003a012426e84e1008a127401f82df00d2087c017406986aa011c1ad804304f601245f98be1042205e2017c01d0092010c1aa804706b609ec4148285124a24b449483db0609008e003803f09ba138406e8215005e009c02480470086011424e809100aa05142c5858d029601a4011405583120614058823b1cfe106401f821501f607f40ff402f807e001c0c48185016239fc2e482150166037426e84d706020d64066807300760f2c02a822706760cf4298860b005e2f243168bc2807739fc01f8189030a02c42e18145007507f62b781fc86b3001c73f803f0312061405885c3042a0374024804700860514397814b01f50c0601f80071cfe06240c280b10b921692146c0a90b99095e0c38189111e224400d4007800e00ac00e4215830a062412b80b083ff30246058be305e62e0201dc189030e009c01d8793003500ee6fd803a83fb00a40fe40fb979e2fc401481fe8077075c397878501f600ec10a8c13183e010437c428586b60d3c48a821f04b1052e14284e309ba135c2708bed1822307c60c814b17150a16414835b06aa09f414240dd81c60372145c0290ade395a0bccbf300822fec021804516fe05e45cf844904e21aec51986d900ba0f8409d89a8850b003c49480fb00761124609421597ce2df42238bec816706140c480b30b9602c2108c5810b122fb20ffc03f030a062405980b1083208ec12b8bcf0ade07f672f8e031cad07d60e181bd12f5069e0db8982831b0754019801a82f3160c21d81ff04e22dfa0abce130c75053e0a9817c81bb10d473f40c781b2037400e402389ba0d6c1aa828509c212745bb8b9d17422e945d3849304e2008a047c1851cf101a626e813509c212941aa835b04f62fd45bf8bf317c22fec5ff80c704e2125c559405b8b22178a01fc06900b630742038c17081630842be83ef030e023c3768e5d007e189c5d18c270c620114603830102f2055a047c06900b630742058c21181e053c5ee856f00520fbc0c381851d7207f42398b97005a04ac0bd808e829f01a402d8c1d029e102c610414f843a023e3188c0680d3303c0a7806900920fcc60b406980d230846078401029d01a602d8c1d06b60d3c0c28189043e088c00e825b01c600ac0584055830e06240eb80550035016e034844d09ae138c21b805b16e2023c1ad834f030a062401580e104b602e2047c44d09ae138c21b805b16e200ac73f406980b62dc422684e309ae00cc21b8e7f01b2016c5b881890066061422684d709c6061c03484370172094c5fc81d500360f2c60b821317d60d6c1aa8b8904f61242034c05b16e200cc22684e309ae10dc02c8e7e80b7016c5c480870312010c76e808e80b7113427184d7010e10f40c3818900b6111c2228c25182e0f2c2c980491c36303c2108069003601bc3c0405b889a138c26b8087087a06340248c17181e10841f8896100b62c5a0c6c44d09c6135c043843d030e06140c48c0f0842226444d8a1b00362f14016818d172d05be22284530cd62ee2017c185005e0614146416789f60dcc31d410b9b7a0eb207dc03b018f111c2228c18818b1ebc0d987fe80cf13ec31d406586aa137432d403b89c6137426b84e1170a2e2c2218b82805f00bc47881bd11f900be0e181b512210016002810a80471124559401d804601c40378069003a0d6c0c3834f030a0624017801b03aa1d943b0875b04b206cc108876a805f0194011840700e201bc1f7801d06b60d3c0c2875f0ec61da40d98b5f177200bc12c828b011a1db2017c1850ec61da40d98213043a2eac37a8bae8047023c032801d06b60d3c0c2835501f6008c12c81eb03d2079c2e181d50426087c10e8027019a15741e583b7005e00ec063402f830e0624335877b10ca21ec5d7806b06421eda011c0fb011e019400e81870312008c0ea8577005e084c10f81f500360f2c01381870312019c06280c70ef503161ad835501be2de413d80c7175609a4557406786b606141aa8db7007700ec06f845f04f638a441488530fb206dc3fc403b830a))) (q (ReplayFast.packedGroup 6 0xdfc22348a9898a131c470416f86de05ba451c365032d22860ec825a913f16dc003403d88e200f244dc1530d5922666de86f49127224c4e484b11611224e25e84a71395224625784bb14b9223e1c08c830c952236285843690fb0dfc2d382e505c607542be487b920223c40c4890a90cb131457f4859898a2cba429ca2d14ca16ec529484d85520e84183403d855600f2425c60705c511ee1be847a90931ffc0db87dc8fa306f40e187d083eb13b427784e91445069e0fa81a703ea264c0e089fa83eb07140fa41a78376069a422c3130759112626384488cf319e40d64449895e12ec4f342d385a611220bbc2a902ed210e25784bb1611187e6dd861e9073318c0e181bd11e120b61bf8185096b37a425a835c905309b41348cd6904f12ec2628956904b144c345468d83aa076c3464823898e12ec4cb46c986ce1b243134055814e0152346c55b0a921a32410c1bb0f5d206602f83671bbd203e3a586ee900b144c1c887b78a5219e40d740b580fa00ac05a46bd898e1af22c0c5810376071448346bd897627222c0c8d7037a237a2bcc2e50bce15e42c0449d8a1208520d4c397030606a217cc1891bba1bd2059c39d06ee02ca028c05109390b1e2838e3b0c8d019e1b986910e96017403380870f6d09be2fb82c6835336ec35e86d7035209bc17c47d9896e2d4a3bec1850ef913760d0860e827b04f426e477d8a1e16f22b0c39d10010f6e28483da8a7714240d1413d827a14ea181c015055e1582079c30301e517ae3be87d9159905660ed8019002605641884227844e01c42d242b38a3e3192079c0f30bd60aca34fc2a7077f0e5434f4119867a0efa055c50d023202aa400c33717a51e0609c87808ff304d474747f5820232023f4c2a7058d1f661d287d88fc70c8c572419f8dc61bd2055c0ab033d1f861b3863a8dab1b5431ec36d0c791cce5ab8733154100fe1c2803e8fb31df419389b28fab0e141ae477b86d61dea3dfc10718f90b1e1b582c70ebd1ee60a385cb0c9a18742208e3a85f70c5c17d47b78b6e01e23d9c6211d5917b62f684710565119e2338d048f4717e427981030da51e7e3af8df30e211e6619086b9074d1e160ea81d7044d0b1e08382c68d7713ec35d478387de119a3bec323064a2732311c3a10c451c76101806904fe0d5c38e456d8efa01a20d5c1ab026a31bc0a5864d0ad91e061ca86bd1b760be40d481f7017a09ea3bec35702951dee6f786e50ef30c8c1d6476386e61d8a1a3c23d068d1dc6157835c8edf1a643aa86ea8edb386426f8e428ed337bc34e46bb8d7637823b1c6910e96374c15f82628ebf0dac27a810703291d06372873f871a0eb239ec37309f61a443a5873c880b0e54202473d80ba37c431d469f8286145c17d869f035915ce2b9860a858f37fc16346bb8ea60ecc1d343bb87021aec1dd473b86720a12222c5df08891cde1c086050a0e192a244c505087e137c24447358e6a13242618b268e6b27a425f89d48e6716ec59f413d827a04e4530473188d6386238ec64d0e391cbe0ec81d704f91cae28f865c8e3b09e4184471588d61c3628284808e130a8c31446f98a0a389a35dc6bb03191bde2618b4a8deb0d8c1d746f19142228c00d46d98e9210c22bcc2e10af20b92090c37f02420b9c019819c8a7f0dc4218441188220d720fdc5bb1a1d07e60fd81f90a7d1b266e783ae8d8f373c13146c582021a0235dc2d918b51ae66ee83ac8d6f08bc147825a8d67143c62d82d90c95011e27a836502020652021c043008e09ea337c3731ba508b6116866e8d5b0aa4183459b86e613ec2cd4677810e19da352c7550c7909c66688c4f04e2337a346c60905c51a161ab82588d0700ac039468186e6374c34c89d28cff1af43474677876601721dfc29b077d12961d184a4888f1424223462d871a0c6c1d646298cce3392313c3670c71188e310865c8c3f1b8c1a045ef823e0b9a252c5e10bbe12922dec77d0265169e0ed84b48b3718ec6f9805c8b3308cc1ae449386ce124c1d745598a2e15622cac46b1d3116360c382ab1ba9161e27d83730b0e06522c5c1dd05c1161e6f982628b031824172457d8226048400d457b8a3238fa2b6c35704f915a66ee83ae8ac70e44193810b018d15661d78dbd035d15561c78391146d152e37185459b760fac5a343ed86ae0d341ad83ec8a7727b40a1899a89e30d5c1a682e289bb26f457b813b147d136615685ee89832334464855c896b0aac00d44a586fa37546f482ad0ab90fc628283f10901110e30f844288231044209823889230ec424881a287db37a41f6835c892f0e441c68a3e89271b943a5805e892300c405a448f9bba0d02165c35d0596096223fc5450a82188a1f0c3e105d111ee1ae8de90466157223cc10b1c7d115e09a844f87ca1cea224c2cb06b9111e09281a4888b17842ae44438c361572220c233081910f633e83ac887317c424344258a2e06ba211c391035d107e2ef840c883704d40be421186fe0842202c14307f3145c0d643f189be10da1f0c35704c10f7e1bf83b087bb0d9c644421787fe085a185c3a106150f6e2358c6687b3114450b43c1838232121d3c36b0de10d661be8740860b00a438a4301898a123a16fc0391acd08b60e8822c83130dbc0c4405d86e60172142c37b186d095e1b88a4c842b0e0c35c42118a121ada0ffc3671ba1) (q (ReplayFast.packedGroup 6 0x373c4f441018202040c3ed4af18eea06d43b04aeb84861e82559c36b037e1e62554caa9062e0c543d74aa98f4e0c6c430428f89de21aa011c28f00452a560c283871bd12a3e1d08de894d71e9c2fa87cc8f43206c3d080ff0fa5293668a87da942f285c665824319b9285e1248247197d26163e688710642222a2fbc8710bee230243ec5f310cd0bee15382fa8fd3187432a46bf862a1fa203dc60500f5114e4ae845312d5163e4c28920850314842c789de824f0a04093827a881b2434228890a846f25dc0e3c45112d5066e0a183190c2e0e546e3410b821606b20abc11f122901d611b840c806725140198075137e31a457a81c715f212e40368aec80eb071c53540338066290201ac5bb12d900ce0e38af910fa2bac0de80330a1e143457d8af1128a029454085bb02ae2bca019c035033600cc1fe894480670dfc564838315020e1c57d819b10fa2bac0e38af9037a0e4457885d30b7631ec1ee82bf0576342c0198cca806b2a3c4a280a715e221f45758a810762071c57c81bd0722021c52687210e4e1afc3a5867d0dde1bd457d8af3142e11441ec864b048a00d40718074949b071c57c84eb0a2621f457581bd14992a3e10a8944838f071c4a24a3d9b7a0faa0e3c1c7137e140c748846109922bb20e3c7571502140c51e8af5034231a408e80dd070e021c5788afb15e613dc37785bb081e1d44367842d089a071a51ecc61159228f46364a8589762bd243eca8503fa2bd4621887c950b2a144df4a8d87360a546db4a85898e2be45eb894494db03bc32c487d89762be2008c015002221f2535c4c715f1298630e8619005d25b61b3896d075d285e2db8af909d62bcc28884510a521c8435f874b07b2021c3f08df915f5055e27385030a1e143457c8afb15e21144288836702ad27e611789f9052609ec6f38a1704b1297628e8663073a1962526c52908a22bca51fc0f90d2219ba51ec65f0cc6147457d8aeb0e220c8c3a887550d9e19f452083670a2a06d450789450a061d5c54084f30a62113422f846115e62bc4576840f0b760f442134a339b760bd232ac51f0ca928b628d8c6a94470c9c1b38a1b837226ca2d5c6910e9619bc6eb8638828b197c1c0864680fb1474280865901de196a018c07d00620512077c5910c9216ac07745db8b56164c01743f78e921d4c6dd83b3035e0016337800500b9012e0dc804a85b70d9c2188dcf07ed095627f845f0a6900ce019825505b631ca0a2c1450bb521f60a2887c88f7051423d488f828a223a2d3c1450b4d12d60a284b4905b051441642c7828a0b1a2bec1450af91ee60a287b8888b051422244a5828a12921f6c14507d9110e0a28442809b05140264127828a049a091c145024526860a289a091cb0514472455d828a39ea266c1451c7504ce0a284cc81df0514099402f828a157200dc145003500b60778175005a00ba407cae714f616ec56e45718ae2173a3a2c80f0dc91a0e071868280970c844d94023845e01a41cf835d0296001c02585b70046096a395c39d0e5502860a280a10e89285e0a28577024d008e0a280230039225e191889693f70d944a749f9845e0a4c14049e986c20c841d649e78a3a1952138c0bd04e120a61cd82911a0d09c6414827093af029412c49d58cc238ca32bc39d0cad0ee61cd83b893a7198401f49cd86de091c0cb49bd86f20eda4d9c8f11b7a14524abc4ef06ca255a44bce3507591f1622885288f270e741ae454780aa1ce42a3443d864617d41b386eb0da61d541a1843c8f07182c2fa8ce08e3b029c223419984860662316c66119410b6616c84828a9f373c28a41a58a1a029c0d245478ba2292a201c38703490ff62868c48877f0a9c18c8617077d0eae1b683ab0e210fde1b3862c879b11842d24145828a225c037879287970a44700414587de153c2a385a507ee0ff41e58145079a100a1fec3fd098a13243e243fd80d61e0c1fbc3cb13660fdc1f9840107fa367a201c40307e60fec6cd44038796365c2008da087ef0f2c1fb8d950806364a1fbc3fb07ee366233cc3a10e3914b628f84e48a57144c1ca8678879f17cc68543cd879a0f3c295852d09c926ce1f7854f0a8e16924d8c2a906fa26c2479c8f3031126a614e81e700f1268e2f880f90b0d266e043859a932306ec2d7c1b7131915062d585af050107862a081e0839b10840e6456b8ad626421f1c3e30935265e1b98ddf02cd009e176848d004d1c4e0d3871305bf0b7c0dc81b314250b7e52381bf13fd03562c482df01aa0a2a4c8c2451cad26164bc85bb12c925f61bc819c92af0e442898e3692a711f4131494f863a1cfa496c5891ce115a66d981c30ad1137e1bc853a89ab137c26a848092532a6c2dd8b36923727ac4f984b913ad19161bd8644922b13f46df43e186fa079c1f049118cde3b140d6490789de23fa206c5bf0819240e2e286010c9524061b0877891fb0dac0ca48f1837223c220fc237083d0f061b583c086b70d6c00385b7069e097a397c371147912560148494809b1cbc026417986de05e2087c365021d23e64c881c113f123d60e2879a904306f4410484986de065a3e8c7d11091187e30f82f4821f1ae40cb403d821e00f2479cdf30ddd23c61c880c691d3057402e83571b7123861c88e608cf319e429448db89be135424248d98702192a450c1d5114123361ba8e74888f) (ReplayFast.packedGroup 6 0x1e3c2ab85490a8d0b561d18856839707640ea81ca85830e6c1488afe844f0c9c19187a68397172c13041918eca1e2c0de877482e70404467413190c2040443588710fd61a94095847315f61d640e5858709c61d246dd87fb0722144c26381af05ea00dc07483f682570404095886b0976219a095c019001a04c408087eb0256233c45c879f036a2032095c1910a92156c30881c30f7e230436a88068203089c1fc87eb025605cc08087a303ae076c16a87610582075443b8365071a1cfc173840285ab15cc0eb81db0f461d84160c34905a904060b9822707f21fac2a4800d0032156c3058129122a064408087a30b0d05ce095822707f21fac1d281db03aa1f3416b8af7064e0b040b982e101f20d940eb81db075a1b8c3728dbb0d22065426588b5102a38fc1f5810b10f21fe442d41738fd60fe4113812b0f9a0c9c160837d02e620ea16ac62106110b063e68549001a00642ad860b025221c448a80ff0322325a0b9c34f044e1f3419383a515ee0fe416b851b0fd605bc1da88ab118213fc23582dd09c904ae189822707f21fac2a4800d0032156c3d1812b0c1604a448a81730afe1f32095c7eb07f2089c3d1831306ca04ac3e6879b0722145440c84030dca1eec2f882c082571fac1fc82270f4604ac27e846b05b21992095c313044e0fe43f58549001a00642ad81db03aa04ac30482e905aa15fe16b83b511810b5e1c88814820f17c408342d585aa0b5c48a87c90d8a22f2113c3f9044e1fac36f833b062615242ad860b0d1a06441b2857f1182100c1c888068aff0d9436488710ebe09bc34883430afd1b261b284030f3e0e443fd468d89fa1992113c2270dbe1ae411185490ab6182c37942c18d220b02113c1d707f21a341a4889b07261b7c3f585510a92075446886c9050e089a364c4fb06ca0ebc17386c88dbf1b7c3f543f98fd60fe436fc1b510210fe63b988d10fd60fe41b288c310220e4428b810b080604d40a18afb0dbe21da1fcc313063a0c8c3d283f904760e942a8854903ae0754113806b05450fe63d285510a92075c0ea8227050e1eac40b8831103620741c78e2b109a1b8c09a87f11b760fe23d5c86d06fa1d823d2c78f0aa215240eb81d5052e089a3b9c7eb0ee61e8e0df81b50f351dce3b983270f911e5e1c888108ee70d943e488c3136620420b9c1730202161a3b5c89f11410b9e2f886e5147e0b9a38cc45f0e311d860ed81d505c70b8c3adc9a305c11a360ed81d50d190b7600680191c32135416e81288ac706e42b146df83ae076c0ea832f0d5a0d24346c2e1023e1a3236ac4ed037a153e1b383230a9e1baa2d2c06f0b491b1e28e860c8d7307542a8854903ae089a352c7db038621aa2fbc019001a04a40ea8ccf19ca32045758c328ae721dc18d87c88207040c1a187a28ae30a9c3d144e389da189a21bc2890751100e36383ac876b0d9435c804687270e441c687fc858319bc083c0f91229040608081070f75040608087e510cd0aee287840283332aa442e887506421eaa0b6c857106a0a24443401d873a0072058c249106900760588a95001a005c00981d903b60dec1ae801d01722c2400385b70026007427180e3111902c62a4855b016205b41ba8379076a0b0430582bb15f61f2464f819910d90b0619e80b082db05b42db800d03b2004c0ed801706ba135c0c284e3003a2c2405c80e3086d0afe5d4824517590aee006801902f604a2058c83501620eda124c8d10b762292058c16d06ea0de42ad87850ae615442a4800d03aa005c57d85a5049201bc0584249857609241238d36857730f41228c3e847b31dc1228c74832317dc0b9c5f510f905b60038de906ea0de42b8835f02da0ed40b98313001a006403583311c9e21b42a4855b0c16001c6f4835f0576064411e81d51af50aee3e9883b0f42207427d82a70bea1b520c8c191047b29ac3f781b30bea20520c8c5490ab6182c0038de906be155c0c885cf1b0d06462a4855b0c16075c0ec823d0486311406c827b193e0ae40cc87970f9a1eac3d28181032218cc1c986df0d49066607f87ea82e7152400680190ab6075400b80b10ec21dcc3b5833d1c9e1d6c30587e701fe30b46488243192505b6006801702da02c43b0879502ce1d4c1d984fb0ed61dcc2ab85490ab607543c285cf0ae606643f38172833335146bf8243188105b62ab8549001a00642ad81d502da1e1403585cf0ae604a46c68d45192a0b043ed87a703661fea0b6c16d0f0905ce6c38d77057606620b6c5570a92156c2e7857300d6003400c812902e607540b687a705760afc6bb417383aa20f40b987a6907b325464c82bd191d15c61bc83750a92003400c855b0ae20ed47278b270c1629322b8c55703ae00340ec855b03aa005c3c28b170ae615c405880d919ba33b46658cd51a1609ec62982bd04d220f2593c37906ea003400c83b51c9e2d2c438881b164e166a5a5c5490ab6182c0ea8d14949b07545264b278aae15240ea85cf142d2c5e2ab85710ab607546178ced1996285c2b9881b057a342a3f7c5f50fdd2c260068013002e0614058801c95ff07640ed83771142227c1ae4afb90da17d446847e78f2a17d43b947d18b960e14450417f8fa205fc3f341078f4e041c3cb47e581fe1f9257bc88b037e1fba38cc4ff0e312bce18a87408e87075c0ed87428e83019c3a041038e22))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc11e8c810c8231ea033c0d3018a034c033801102e6222c11d838b0aa215242ad81db00462eb423d87830261034e008838b05b9031600881730082064205bc875072a1ffa033c01102e60e94080817f002205cc08083a50476008c314404980922034022882103721f0a01cc37f00a900463c782a10f1e155c2a885490ab600e400884c100ce1d5c1c382d880cf221c3c787eb06ca0a5c05b88b1110e0a1c42b838f075e1b8c6dd83eb1021004605b80391162221c3c782870a2203143f5836509de034c42b838f1c6e019c22880111149034e14b878e80cf1fac27783650a2215a403383af1c6e03e445286e5089a1a440cb80870eda12ec45e40c580722a5416a878f116202dc01c8a9510220e2c2878887050e0fac6dd86e30dea085441a40b7910e02dc46481bd102102de4ad80398f1e0a5c42b85490aae0a742e788d11162221c14385510026156c00b881101ae030405a81b9037a06d401c87c909821fac630860b15f631c205aca3d1c5500e605888110a92155c2e781b500721fac053871880e706e471f401181520042033c7eb05f220d2024c82111e901163ff88211109010603580c4807320d44648249102206f40db888715fa1faa016c379030a019a015c4ed12d900a60f586b6804f07bc2d3402581d200dc3344021804234240128cd9043215ca012c0211a1200940138ccc804b00840128d088043086c66c8223043e338c0108ccc804f08742b94025804215fc671402199ee008462b80271a06037c01240278042315c0138cfb0052344402783ef081207346848149186100a60108c57004e33ec2c18029039a30c401580d90b42342420480448053009c67d804907de0ffc3588d08804b008462b8029004e33ec19481f91a12344401286890d561cb42008d64804b08ec1228243004a30c421a80b4804300a40138cfb00920084681821709163422010c021186200e413480bd004e33ec024828703ee101c0fc868301c6344413f843b124a1ad4355856b0516009411d8435124e02dc1e8892b07b60f9a010c0390ade009c67d824301ce01dc354802101a6108421d8d0303f23442013c02707e633da013ccf700e60104681840b005a0bbc013822519e101ce68480d50b12078c03940d587f63422039cd0907f630c42b285891d6e034c09b8c3518ad01061798c57008230c4015813701b21aa4376849519ed01060e68cf6805b038c06f8c3118ae090c06a8cf6804f07242c48041005a1ad437d8201004e24b2022c2ef008a01cc1128175039233c2177c225194a07dc678830d05de25020e4c1c918fd15fe11085738c6233c2219c0810866105a0c3c18713420d6a2a3c293045e01a2105c39f045e09ec10583850a8e26840c387708a8f0e141cf822f06b60ac44fc41cb8a3e072a0b2c365037a1b8c3728dbb0d220bd40b28194857f0afc003404b86c2012a0e5c1530f6500461c281ca8017002c0084047837e011a26ec50b12050fb61a983ec888300cc50743f78b8611020fcc4071dcd073e0e781f8879b18cc3974303830e0c0a17fc7b9007d0b060de880482b3075c0ac40758a3e38bc03a8a60857b147c5308658856f147c135c37b073a099e3308a6d13a90666333825c80fb197c03e412b870a172c38b4023804620d40ec81d5050e04ac3c782f10dbe221a0b9c3850ed605ca0c8c19115e204043ff417383b2076c16b87d4804720d4011812b86ee0a1c049c8a10b6e001c033c1d903b61e4a011c023106a07640ea82870126228403c869706be0e141c180870262019c095888a80cf04c404387eb0202019c1c78173015213740cc806b130906660c0808703ae0754319805d0d1e1a643aa8263056e0af436b8267197905ce3f5879509f60c8c08740678fd6019c42d4093804620d4143888702e609ac0494173850e16dc00381d903b61f54049c78f050e07540ec82f101261fac1af837d0262215c1c788d109f60f343cc83f70f9104ae3ee806789f61dbc02e4023804620d41608886804720d4173878f03b2075414382f10fd60a1c0ea81d905e20d9401188110a2a1b8c3728dbb0d22019c09587cd02e60bd40b28db2825707640ed854680470a1c18981d503b20bc41d28549001a00640ed8573033204a40118743070a04ac17f84868ae70c4c0ed837d004615ca2a3c385114216dc0038ec889bb00340098019002e043c1fc84ef0de10fde43b83350d710f361b28af285e30e0c4eb428d8aa215241e640938aae15240ec81d504b20a3445040218042024c72b42d98a021e3c2ab85490cbe147432482550ba10b5e13582d706920b643c785570a920e8432f817f0e7201542e882e10a1e192c2a4855b0d66137419f426b8a8e0b5c1c5834905b21e3c0eb81d90026075400b83a30ca2035c135827105e20fdc0b6426b87160d2416c878f03ae07640ea8c4f18aa31340b6826b07ef1f4439c825907ee1f5c423808707f1151e16c888685e3075c66883a30742193c32f87f7107e338c42882f105ee187a1fbc31305c10b5e3c782d907ee3394170831303ae336c1a482d70716155c2a881d903aa0e8c2f1816d1a2600fc12c87eb04d6211c043884107f313e408743f785ce0d2416b83bd85b2031606287a30fd50b9e035878e818b03143ee42d98cc20b62170c5510a9216943c242dd95fe007216cc37b0f1e0e7415083bc85af) (ReplayFast.packedGroup 6 0x42a0abc3a10c361972084c46f09b101960da83ea805b196c0328349005a13942d686488003055c46580010fd902ee1b0894e8003000425d88be8003000405d8109148612bc463410987b602ee26382110a1206143e787a918b637e426284af0f6a1f04235851f01aa13943d8879d0102087c1b08513037a0e4401184570215000600084c700060844276863307920f1c3d486eb0e921e740c188248007131c111400189da18cc1e483c70002149405d87490d16060c121800109da0f1c1e486330a4a02ec3a4868b0306000c0b1880307b6037411640bb8176047427681a106be10e431c40bb83ee000e293852509da18cc1e183c9078e02ec34587030852021c00140bb8a4e07e40c1823d0485000e25d8c69117d000627683c3078e08fc25d80bb04222f6404380010ea21b3c10c8428800312ec05d8211023607345ec823f02c6061415a83c30006000429e8c7919ea042433a86af0c4a18bc67c86ef0042339c41781e50c9e05cc66141cd897602ec5ec80870422046c15a823f02c60f0c00180010a7a17c45d98c79021219d435781cd09c6095c440882f03ca0e7466182531bd50736276863307860f241e387490ea21a2c3678523085102ee0e685f1047e13b431a83c3078e175470e81a118d20d7c04386390ea21b3c21780bb0b7620aa0e6c23f09da18cc1e483c7095e073443486eb0bea1d4c5e388090a261a1a0e6ce1d03fa31a42ca8087110620cc2dd81cc847f08fc0fbc1f70a26090e25d8808844f12ec44041f782c613b431983c9078e12ec44e81f710d2202411386ea847f07f444481a106be0474276863307920f1c11f81830a260e440c8868b026a1b8c422817c847f0f6c257880a847b38743f9422d845a1d740fe8777037a1d9a116c789094e1e1a113c183131500f601e8bd9044b015c05041f98b7607e2111c4bb0f79087e19183270f51086e28f80e6839b0f0c1e381cd0fc1086622888ae81b3141c06c421781f20ff2105c15711950806259866a81eb19bc27d80f483f30f0c1e384f70db61bba0abc1570cc61c8c3c8415782ae22220f7c3c3176d055e0f78157114d07de2d182110f7907be27f851d0a62117c3c841e389fe116c29841078e961a44337810704c5078628d8eac82ff18140a3404f809e12820abc1571d2611340bf889507860f1c4ad88d309ee13243e58c6110de1bac3a886cf084e10a42dd808707aa20da0abc17f112a12cc0bf87ed03c6197c46981ef0f9622cc0f084f90302055c28c881283df132444a41e392aa078645f817f097e22520edc355069e01f20ecc3a300f9075e0df83b483ab0aa4197830a82ff05fc4094137826e17c41f884d50b6e266c72141cd8ea21b3c21741c9870e01f2006c293001905fe4ad817e8323060c1e483c7099e1a8c0d64125824a24520c3c3670a2905fe46981910f2211840c385370306147433185310c1a220428181c906e605fa0c3c461030e14da0c8c19111a60d9c0c1851d039222fc30684610f21072631983c9078e13cc0c9c68b0db1064628c88b282af18cc1e483c70d0e1d4c31386eb0be223140ab886e830f1464331887e82ff198c3ef4175874201f20b9c24f05a5040e191810282db0e9c33f82fa82b30f1c1e4867a8293074411f822c826f14142c3826301f21d4c33b8cb082670c7418f8319135d04a608680a081cf0e741bd850b01cd026e0088129025e026c29d41318706068a091c3a30526341a080c73918ba0784525400d801a082a077c00d030d039e006826681b3003413540d5801a0ada069c00d057901d600680748063003401840c5801a176a05cc00d14c102de00680ee80fb003403e40a1801a0282058c00d111d024e00682c680cf00342be4049801a1df2022c00d05fd01060068444805f0034221402d801a16f2011c00d0245007600689a0803700344724019801a133200bc00d0265004e006802e8023006c006c01d0082003400881d9003a07543c782f10aae15442a48013002e173c00c846108be02c470d8d8119ba360c33583f5051a361200cc01d1d26005e173801d005a005a006c2e7003a00b40068017808a00440ec81d50f1e0bc40168022801b00440ec81d50f1e0bc401681d7001a004c00b816d074609f4416827b05c20cfc28e8503001a006406c80df0dfe14d474e864d02b1008e2ab85490082173c3338022808b01240224023802207546878ce5199e0914011404180220b5c54a401d8022024c3f5888700ce007417380b70022010405c8bad018a035411340c5817200446728bad02e6003400c81d501ce04a463b87a101a6285c08780c5051d034e008864101a5039e00880b9175a035205cc01103aa008c15f80b901ab0e04069c2d71bd102e6113800d003204a4436802303aa031412180b918e903161b283ad0dca1a44087819309de03fc3e14041803a0b9c05b801103aa199c6728ccf0046010446840b981fe1f2205bc8870022003400b810102e61e3c06280b701710316080801102e6197c16c83810bed02de22f88dc8083090c122859a803b1b7c02083bd002205cc00e806b0ee9010602080b70321010602080b78022024e00e83770125019e3c78067016e004400e8040816f03141c98011003a02da062c011003a07543cb881f057e2a3c008801d0eea1f7440f800d003207541708335065a1ebc43083890252)) (q (ReplayFast.packedGroup 6 0x63c02841df898e077a137c98d097a288207ec4e101f9099634e86910e96254a130c39b045e0ddc1e5813f0a8217320efc521123504fe12f857704b104c615882d481fb17b41ae40ad88de17b42cc8012813f2cd431e403b881e030401d400180022542045c4bb161501ee06083288043141c03d400180020084159826f004200041798bcb011609b4252822f06fa08ec2af81f10b92096c0568261013e333c1f78bcb056a123413b8275096a336c1f28cfd125a1bec35581de815b0df4056408b87e6000601082f30a42199c1e3800080ef147c2e085c7094a02e47174001872604c4483826f05e60df401081c70a521c9c33e87210d221c7c6dd85210cce0e8c1178465177e1f54152817717822ef413283f507aa0d5416e82e705de0d944518db312ae11dc07e839105ea0b0409f86d700ee022c34585a900010bb64fd88fe84db14842298466804309b401082f305da0bde08f873085db0d3c136c2f304de08ec13688a909760fbc0f38cf9060a333a136c02105e6148433385cb0e6e0b62010c26f07e20bcc098826f0a420fd4010864d08ca071c0078d0107aa0b74628895704da24ba010c3f705e614840ea83f50262241c137802108ca071c16e82ef05ee04d417684a087ef0b64179826f0a420fc41fac46b0cce1814283848087e709bc1f8c52108ca071c68243b58c9a0ed21f3c6070e19014e235849b00a63ab21f1c4bb14410f1e0a386030bfa0f221e0c50b01610ed61fb80b885e725441378c8d127a0d841f183b50e421c9c348867d078202ec17983230a2a072c46b43b5876a04c44838c8d12d624f41f1851108d609bc3e28529089a0f9c4bc83850a0e259438a84dd0b9617ec6d7851f008a0f1a1f3c26f0a221f141e286d512150f8e09888fe87ab12ec47d43c9808201d21e3c3e300250f1638a89a30e610ed61da84530262241c13783c70a260e4429487270cfa24041e243c7898a24221e2c4c512690f0e28f87b2877b13bc2748a1082a3127c24d81511dc90ed6262894686ab253447d89fb12850bde28985290a561c7c519893e85db0bb417b818f19a504c609883db06a90e4e289851112190e26119825e86ab04c41a7c071104d0d261178ec885e724fc4988905046f0e4448041318a420b640c2851f08d61424272826f015e084409884650b0a188c099833f05e608dc67443298a261eda188c133067e33a2186c4a500990bfe12e831102670c3409982fe864b12ec555430d82660c32188c25d067e33ca186c327064626b217fc9b9064a2b0a17dce9515a217cc56542f9898e235a179c4c711c50bbe25d894285cf12ec4b142e389762532170c5b500250b7625d890e85b312ec26388e685af0aa418842d58b92170c009412f89762ae2004c009025d0b4e2d883f6802b005423886e0858f0d8444b8528857f131c25d89e0857b0abc3ea426f84de398a15bc40f08ea109a137c26f051f244c146c1bb11d909be13781fd1919071e0e38964851712ec52f426f92a209ae0de891284d311444a542678976239a12bc3170ae1094e25d8b0c849f079c6ed80790c7e13c2124c4490dee27b2023c327091e011a122c5c70b82004a121c31d0e8108fe153831904dd08f61b58196845b1b5456d422789762d32111c4ed0a52381c377421f8d2223a210cc0f70021052628c81f8800300040a4402580020092002c0010009073e00081ce841713ec1d341f9863611e20fbc3e916a5079607c8b1e83af131c4f841ab840619e405e81aa83230e6419889bc83030e1403e4159864e075a07ac37d03ce0aa417140c58dc61d241d680b78c5e138a032c39105122264032402d801e3162001c4fb0d1e1d244e681668003204c105851303ee0004277818107920f1c01680030c660dcc26786870d321d4c131847d117d00b601686330007000c469402d841612bc001800103020f1c1e4820b09de144c3438753016e121c2f88263118e11ac0ac872103ee386401640b780020604105851309de0f1c1e484cf0d32000c0fb80f901ea23f4439811f098e1f3a016c8ad0f8a22da001c1e5000611ac28381910a3e07bc64581cd0c8e17ec05b86550fd200b205bc0b7018a126a0e6c51f039907be28f846b0a0e190c3248601039b0d241a780d30b62196a0c8c1cd03ca000c0c8820b0a2607dc00084ef03020f241e384c703f21a740f7867a83f3082c00084ef03ee079428f8391000611ac28382f5026a3ab431081f90ef21b94348819501f2120a0fcc46b0a0e07dc000820b09de07e44fd86e50d22065407c84850c0a21ba0fcc50710be01ec3d641cd83ca000c28380d511110646105800106ca0dac26386610a0e1ec403d88628007000410c819100060d9410f419184320e4410f40038432087c0f2820b0a2607dc00084ef078a000c085819117362eec24c862b0041000e10c821f0416144c0fb800109de06041e183c9078e04d41118003062607e40be80f9032a1a3c5db868a8007082c28981f7000213bc0c083c9078a0f1c1d686e30d162eec2cb8003039a015c0368e1a8447086410f820b0a2607dc00084ef03020f241e380210c560eb4371868b03ee07ba10fc20b0cc2089a10cc1f7078633e20fcc003041507de000820b036e204a0f2c8c5095e082a0e6c20b09761e1a0b9c5070032190a07ac00103020f241e380f482870d940da81430a2e) (q (ReplayFast.packedGroup 6 0x26d44b6898d0cfa0aa4143850306fe0f7c1d68d0f0c260c4c33c8031029503b61c8818309ee0d9c31987570f8e26342a789b5055205dc37186e51b761a443a58195032e08e4218841d13d6041c4f785170d1606b40d780ed028200120bbc37d06ce0eb4189835903ce1d6a033c9cf11da26fc1c680670eae263418e83f907aa265c04385f50b6e26a44da406787de1d4c3aa83b30cfa019a0adc1350c42078207ec15b01f904ce0218521096207da08ac32106c20ea2080cdbd06c60e3c21b407f873a0eec03f40fd82660cfc65140f38d820932078c32d0d59036e02189748177010c224407f86f20e740c286611496316c6fc86cd050a0404714807f0cae0d7417e859e815b1144179409b80860fa2047c357069a0b92040c919031223da03bc20d1051016e37180030de90146235852c8087002414140298a0e322c0f74009871200a42638009037a273a004c029098e14840048001011e398c1bc82d908d6142426f8491010214b2004c4c70086002425d80f113d5010e26385af0053131c47684c700520a04004804300a2016c03b801509d6144c29487270cfa1c843488067939e269c15982ce802b143c1c381850746147c310827502ee177c11a8279002a0b5c0aa80a100cd01de140802909d6144c29487270cfa273c1c889011369016e27585130a52087c390405189d6144c028404389d6131c14085130a521c9c33e802900120e8c290822f008601dc1c28115067e04cc07e873906222ebc3ea805b0bbe178404d80ad1306260405d897e815b04cc47089b9135e08fc4e4409b8a0e0064240405b870a01dc14983a30a3e38bc4dd86190c3a167c07980cb01b6091405640438012131c01485210cce010a014c2810a2613ac014852901361c8402d821f8d2209fa04dc4eb00a314a4390874b07dd00a600480510cc200a2028c51300120a0404d829900a2087c27585130a521c843488377059627044c789b7072a08f4130832880a313ac14085290e421a4438f870b06ee002413a80510bae0b2c4c78277136e103c225823d04c302f4043826085971cf44c6427f934e06244c6423993ea1f844e741e9866e0ee20b8c58f19fd05ae06480cb00210596101871b00d1030e1b280c302ca1454347816b1465030e6d9836502ca05c428a40298746147c63285df01a6196430c85e1070a09140144077870a0e8c149822f0b1a01dc26b800706b616dc05186970c9601340f885fd008101de1d18293045e01dc0618697014607c418640438746147c149822f17960bfc632837d0b1a129409f8043003904561cf8293045e097413a86670bc20e1400680cb01de0d2415882af03e5026e39c809a81e30a640c2846b0a12137c08a852d012a0814065841704fd026e1bc8185053208bc052823906920bc4130897d01e207a4065809a822b0de426f8115014108e605282ca80a30cac1eb40098012277c00480510376295a004c05100120a3a0f2c4bb16a107161508c2a8013014400489ab037628e2004c1c500a2079400480d50a1e0fc2004c1e5133a079402883f1001208441fa4009838a01440f283f100120e5c0c189f509d618cc4df89b506da0a9c18c86eb0bea1b4c3a480f90dae25f411580a5134d00261ce827506f627d42758633072e060c1bc8185136a0db4375874907ee0c0c4d3822b0dae0a941ae84590b6608e44be84df00110fde24e83f5897627aa1f8c991133907960e28051038206ec0f280d50a1e28020f2c051037629a40e2805103760fc40c881e5063f0e741bd41e589d6290451d831f04ae0a9c2fa8a5f03ca1b4a1f9c2a10d4d0646150819087e306ec1e9c1c11401088e0db898e80b7143c06a405185060f4c02d805104450be626389f48577131c15d422387e225e4111851305f10fc60008920878725e4377892080a30e240288271898e26aa028c05b038a0a8427585130a521c7c6dd83eb072e06b409a83c3057e147c1ce846b1d5a01446db84eb072e0ca428985290e3e36ec1f587210e9609c432683f30a720fc454c43c387860afa1f9c7210e961bbc5a443f18dde311c53a40ad86b601e40f480ac87df269c37789f486f70a846db42cf8882062454041f3803a091412f8079046615740f98012837f23fc0c4892081b314441f740b38cc202ca02dc1c50a3e19841ce86590c32035426b8e330b2203641bd805b1c52150c2d986450c1e0d741678284808f06fc0234065836a01920a1c39502850596277816487df13ac3e243e5800225d21ebc29111990b2e1eb822f07360a441ad837705950f3619183cc87ab0d94201410b8722042a024c387009107160e283d3898e0a021e3cb0508a22c1a0e2c283098e26ac0e2838909d60b0406089e280570e3c0154389898e2672182c23104660f4a0e2caad038a131c18243558a22144c5224305938a271c4c984eb05e70e5c03d42ef8512269a015c2890b7600aa0c7c37d031d0b761c782890de90b5626389e285670d8c4a741c5856606f40e2899c857712ec4d242b3898e273a141c4c713bd09de26389e484d309a44a4406780ce0aea10fc291066e23320c7c74b0e8e087a000c00100e2063a000c00105360ddc4e88001067a22a202dc05b0505083e714820e84eb147c311420f8712178a07bc25f027e1732056c07904be079c0f583570aba02b407b418f898e23b2028c51f041e) (ReplayFast.packedGroup 6 0x13b40b1812b10aa2ab4504839106ce031425d8dbb05ea06bc00286910d321b943aa80b7030d001601b8005032904ae49786350a42199c1bf811b019a069407d85d31a1e12ec4944121824212bc55e4121958209c4010812e822b12ec51a4111873a1984400410980721c4a082ca7b15ba1bbc57340eb83da212a068cb430d8a2d2205fc4af10c902ce26389b4808b01142f140b1898e2632048c04313dd019e5a884bd13e9018626389ea80a712bc4ba40518422099a017c0eb039d009625783e4803b06cc105401980c205ec10c401585422c4c5728015001a2d5a00ac015050e0a5c19180190aaa0eac00e40198aaa0d841d786e50e961c44012801906422d3c06e89f2804b0d842aa83af0dca00643b18a2680330d8400c401d94ce2d3c00e81b513e60374513401585420a7400a401d962606e45334015801a1ccc0338163002a088433385eb1b21006655f81c514cd005614e85d3001b005400689d3002a003405485cb135200940b18015001a00fc1c281110b96142c0548147053a04ac03c8353046607ac017801d003202441da846b0a3e1974022c5930935007605481410a9a183c10785e7003a1972017c015001a02a42e5829d00f207ac0958233070a051c0a0850b005e011400c8209043a0342022c60f0212007626d843e801b003400e8ca10089007600a829d001a079c1c280450c0a00741748357055602c46ed401d802a0a7400680450e6e16dc0038025022e02cc166805104a200743ea86530c9e014c3ec4051801a005414e87370b6e001c28380251bb60c1402887d881670a7412780b180b20072022c02502c601bc39a400d802a02cc02280b11606045450984f9004a058c2f58acd001a2ba4153811514260054149822f004a0e8c16f83a70d1e1e0452340b1808a04540068025017e0b7c57282a7071a01141d1802502c617ac00a8293045e27a405887810dc502fe0128ac7141a2bbc24b81f2801b003400a40b194aa07cc4ff404596262cfc55f8ae5071e00940f9813c804b019c0128015007e198458940258242019c5338165036a0d9400a83850152172c0a08419092e08ec0ab8ab5109e2a9c0e98519063a27ec058810b0dc61b9409a8dbb0d2206bc05f8045156e13d44518195020a00940b440458a3e01120abc0150152172c4d48156838b07445a34157836a00541c280a90b9605040ab4045808a3ab20b2cc5d144d048609e80670242299c00a800d157e005400685cb015226a40abc365168e1f8c0e8413d944e045639c80148223015416f40fd855e04442364091827a03f200ac015038a2c4a039c46b00e60f242fd8714802b055c5508363002a2cfc0488af914ce0c741c68c5d144e06d447086e30dca36ec348840516a601d408a8ae5047e2d3a063c38d037207e2048ca6700d62a84063828702ae2d1c28c836313e60c9c50d832703720e445a986210a2a042c37181351b7602440b240c780d60e4400a8b3f02ae2a841b189f303720c9c1d486e31b76031c5a980750c42087c572415794ce2a8455f81f1071e005459f8c5d144e06d40cf8015167e317451381b50a8a2afa0a4c6050e2904262ce815680eb01d42df85c5079202e42fe810880eb142c46c841f0782180c2f08074822b147c235873101f2065426581ad026a3ab430c83c900e71804386401594ce10640338015072206e45508af906c605245a3401580e60e4420c806703722a845a38ae506c60c9c1d6856302de1b8c5a98a271b7600541f58abe81632aec0e88b4480e70e9420c806702c60ad408a833f06c20c841c881b90306083427c80ff074e2ec43478dbb00e602c457c420d822a0d8420c806706420e440dc83ad0dc636ec220857b168d01ce34d807314fd045608a841900ce0c840dc820d0c42087e1c88361075a1b8c6dd8b470a32042c0d78135017a0a5c0b2c39f02c9083620c806700962d4a0f9c4f91565045620c8067157e04540f8c289154104561c881b90a9604520e8ca3d03a105e61a8812786ae0ab4093410182020faa091c32f024502c627c808d10921a4c36583b3062a0a9c161834702f101361c2822f04b6379c1d1858d03e201342f085df094a135c0584121836a299a005cbd90016048404a815f80ae0042091c0cd0552372c08d837f0af2057a033c06b006100361d18293045e0e1400680cb01de019c15881f3041a178409141299bf2316c02b8128805311ac01441f7863a05ba0e9caa7146e050e18e814283a314541d6838f146d068e0e881d30dad00c601888ec832f13f4475403180621c1c4f9419388d2064a018c03113e6065c476875703ee26720cbc9df032e27cc01889a7133a07dc28189cf072216ec1b384f70dde1d3c3a886cb0d9e278c2078e93089a10b404381a30e4a0dfc07c89b50bea0c8c1644197832e27ca0fdc2ef139d07de4e781b51319065e4ad89f480fb0e0403e41778722060c15383cc80ff198403f414b89ee1d32089c3730b5502861bf83df022602840d141418526379a018c9f312b600c2034c29700d103a627c88a280cf08bc1cf82bc806327cc4ef803100ce174c4fa866301d103b62ea83ce81d307ec4d340678536134a01ac3eb13c500c64fa89f30062277a002c0e9000900c64e78067133a13dc476839101da174c01889ab134e0a2401a4031872213dc1b389a707de153c2dd88f30eaa)))) (q (q (ReplayFast.packedGroup 6 0x6bc0d180048017018c035800a802712bc588400b80c6008400585210082199c009805280830104031401380260bdc2e9404180e209b2009c33b023e0dd4048805b002617bc17288db03da0ab402082e080270a541d186070bfe0104009827d0cda16d4102808280b7019c2ff808e8043002c031802100a5002e031805b0a420e8c04c83a500c2199c05b8dcb007a048c268865908fe382c19d800a816f0d3c03140b1807a210a04cca8d011501d627684e9153901860318c5f00b704bc14583e300b6018c0308391097612bc5a681d500ea2bd40fb8b3680c3016c045866100c1016e097828b07c607d4044806303aa323456981e5150a0dbc28982b500c6058c1ca808b00b636ec0d681af129e12ec37288bb016d02262578226810302044a44011874616341be8293015200441ad834880230df4117829301520264015825f027e02c40084063813603041808089056a002404c81df0a0a11ac02c8063022e120a060c06f0111026611a80c90826026404240b18196049a031c063002102462f0861d0e55022615a800905b20e8c04484af12ea3b3423585df07ce034a044c2b5001214840298075151a199a03dc1330121019e1ab80eb07d901861ba81e880570a4c117837d02c1003e27684ef131d00262578003800600ac0708a63001206ec4ba800f053e3a8c4f7400f94c606dc0dd839703060dd44f78339001e2a7c5aa8a250c66168c08d8bd91676021c03d400f94c606ec39d89ee801300ac001800907ca0a7c751816480130384015800314c60e5c0c183750012059419c873b153e2d54115863311e6289408d8bd9010e0182004c003001203644ba40098056000c044800f001225d429082490602117409b81d680131984004400f92ea2bf4512400999421122001c02b01c2000c007831f00ce06dc47f841900120ce41428001072e060c1ba811b17b2021c4bc89210c6601ee11580618dde0dc42dd80fa801f000c015839d00c2003c1bd8001078637cc0df402f8832163c348874b11fe06240b38922801f00ac001806108320024017803d001d019e18f891280c3106439d8008800700ac18f8002808b131459440038006259200fc0050359000e00182f71919003e2e98521038e11940b84003822200ac007800300862bf44c840038056044400780e100862bf428f8003053e02a41ad801f0182011415f401f80ce147c02180450a260e5c0d7826f003e0182033c0430a3e0504022c46b0a0a0b4c235851f07ce02e4022872a8007019c021851f01ce000c282846b00f6030416a407b89da0e5c28981af0d3a044c05840678086147c07382f88007019c15d81f5000603044f180d1143d000e1b8822b0c660e5c289818306ea06bc34e86a11b761a4433886c3054a09bc0ae866f003e2124195800315e9003e01580e1051a147c1ce837505b20004021800f00f62de437c84110e620b4438a41418086147c07381e48223044452b82f705150446088802a827b267c0e08a028223044409e804315fa04aa09ec04315fa04f410d804282570f4c4ce4111825604447318043027b26745348a010d8a0f1452f412b84220a2a07dc7490ea21b5c36082a50b160932044c13313b900be07d83e4803f0dcc13240038e96098c0b385670c66007c1cb81830456022400186710b7209cc2f2802e824313b42778a0281b713bc27489fc8187106c17a407b818225aa023c0390b02168c41c402b81b600ac03d81bd14c601ec0e181bd008e280203dca49161e06dc50a804786fe015401e80428057036c070802b008e01ec5878a25018627bc06cc4c500da2cb203dc0e1008e036c01580d900f6048409582d5098a01b4590412b86ca13bc1cb83eb01821a746dd82c10d2211446d980f9018a04ac3988b408257030c25d812a82430e5c5148367018a36ec1f58a1e80f703841cb8b15142a13b425d8b0b078a0f1c03d8b0681b3011c07080db0056036409080c3097604f40958021008504f606184bb029204ae5a189eb07d636ec0ea86e313f62bd2090c4c7097626340108a2081b3131c25d89cf00422c2a023ca6301c2036c0158521008e199c524838f140229a412e8a41063a27ec1ea88190dca1b9c2f88a5f0d221b74235866f01f23afc52b80d914b5045607c8e18808f038406d802b0242010c023817f14920e3c4ce8a5f02b22802023c043025629240a4899d008e297a015c02b027a00e407d81568057050408a8147161e05942d18b55153e00ac59d4165898e27ba0a3cc5f028e055e09989ee828f317c38e8448822b00f40a3839700861c7416a83eb1b761b8c08a82dd03f612f454d4147807a010c38e86bc82830504531413d81f604f20a0c03d0422208a09ec039008504ae5248289145d036e290897500020a8c17580db027a20e462f85a3025504f607080db12ea000417585210e120084489800105d60a8c0078c4f097603044b4412f89762a6a095c5d30cce163c6c5412180420a2a06dc97500020bac290858101b61c240a48c8c808f011c5004115833e0aea070c037154902de3488004806f09c401b80b7125e28e40db8a090672046c4be839d01c226f205bc271016e01b42628aae816f00941388121006e04bc0fe8a6f141223cc02982f7156100de1388037016e06f40e189f7019a045205bca31036e281c1088324806f09c40908a390a26) (q (ReplayFast.packedGroup 6 0x23bc46f86d511ad003e03289828013002401e806b00c201ec00880b3098e002401e806100f602a401a829906b60ddc1ce822f06ba0a9412c81dd04be16dc4e98afd00d6003c03b836b00b601cc03a85f50632027a03bc98f13020c641b6807680b700f4035806115fa01ec4e9805a80ef17d404f4035873a00d42f0807680f700f40048299185600f4035807b098e026203dc03d00c22bf40358051007a018457e806b098e016e25789ef13ea26343cf83c513d500f6263803c8087002c476402d805a010c029403d805a23b201ac22f05220ddc1e5835b026100b6012800a8013131c0168035001201ac03f898c806b12bc1f2800b00f60024073851f12e900b62638009005a0184073851f00d60fa2016c18b0a4239940c5802d125e2594489803d12d500b600486610a4200fc02d8e65005900262638009012a022c4764009811626ac053808b001226d44ce8051188e1d246dd8034814f27d4045c08b013701ac012408f801627d2045c08b01360254005828e8117002c053808b011e010c4c68afd11d9029e0058099800626d2047c091011e026204dc00b00a1026600589aa812b2bf4030409180162672047c00b13c60fac3b489f48117002c187402d8bba00b2044c11511f9020e4b8823f1289020625489ea80eb06dc47c407380e6088c09e4073837604f2033cc5d00c101964bd86d5131d0186035809a8043008437240578c9a054202acacf13f62b22026c9011b9e311a003c293074600ac2c6804d02d616dc2e38179000e3752028c991025501162798972805f06d4470402b814600aa004c2b5001100661d181aa8017015c289804500aa00bc00581fd00c20194001801914f61bac3a986dd00a214a200cc019005e2a8a032c4ef09d6281202bc02f145d01560178057036e28ba017c00b008a07f4039851300ae06dc02a806100320dbc27781c70a52163c390874b005e18ec4b3406180b601540398057036e01144bc83c500a5016e02a80450016141406a805280af0154005804503fa23fa02ac06d00d613144ae4045991a12ec03680448033002c19e8285001700640058a8280270f44580400b8032254400c80550016000c29080130c6a016c2dd806107b6175417d805680c3006403680be80270064005801300ca0f6c129405b8032015458240138032019c00940378b762c5200cc0610032016c02a891c8033020402d80550016000c0328083003213ac0de851300ea1b9c36e852908aa01b401b407580ea00660018e97072206f453e84bb018a29dc6dd82f5026a00642578a78810729cc36a8a92810328bc02dc05b00c301cc275806b00aa000c030893c80eb0e440de890080c30e440de851300c101ce035891280af174c3338dac8033047423581a1094605f41a5809500ae006202dc05b00160f6c001805500e6295c03a84bb0daa2ce203ac4bb15b101ce02d800b07b6019402a82e680cb04a4005405b80aa002c044811d00ca019c25789750946021c039805b00da2162039ca6510a61bbc3a886cf07b2296202dc391037a016a032c0550006019c257806514a5011e023811d044a128a033c00b14860222032c22d1679016e37785bb0e920f746dd831301850156005805b07b60154029405b991a015600580dd0116002c02a834d07fa04340558c5d014e0374286806700ca0e44039807500b602f40b58329089a015c4ca80d680e701541a6835f07fa04340558c5d014e03741c8851300e613b402d80bd02d606bc34e8dbb0e961b8c31c82dd157217e407040738722144c039805b017a06bc6dd86e305ba2b02039c16b00b5019600580dd00da01945274067801603740de806d0cd6019625c8a5e80b71ca40af40519522114454b4047829a03f2005c06b1072011c005826906aa23dc27785290e421a44040400b808e01ac41c800311fe016c1c880511072016c289800b0722144c2778061838e0b1a02dc4ef07261034387887a80a3258448f893902dd002e0018917126e1144005404780d6254403588ff12262484001896b00ca24bc49e84bb12e21b544bc807300a500f627580ac806f1b54545400b89de24dc499808d03861c3c07440038016000c27784e909d600dc01e8047042200e447381bb121d011e0058003006e011c028800f03760482028c5210c5a1c4a023c4e909de036c0dd8988807b04cc4c3821113b500de005800309ce372c27784ed006e00f4023862d1451011e00184e71b9613bc50a403d83ea016c1de40378016000c2738dcb074a06f402840038016000c01e8581007a011c09980371339011e01e800300161484084403d806e011c0308211007a2242030c003001600dc028ca0103862922001c003006e0e22001c00b056a011c56980670005011e4898037801606dc0dd81bd006e01444c180470422010c4494051801606f40288211006e02c410882e280a3002c0308037801606ec01b89910422014457e80ba806f00dc15a8ad30006002c033c06d095a19aa01bc0830b46046c4be808700ce163c1ce8deb050e023c49083710c761d44360824b056a08ac5468036811f019c4bc4083801606dc47f4067801606f40dd805b00ce317c4e740678016016c030c1b7037a285202dc2b5073a19841dd80090d9a398a005c2b500160022020c7490ea636ec1d9804080431a440104041835a00866dd86330306) (ReplayFast.packedGroup 6 0x10612e82ed1289008628c896a803f0064005801f0a2e008200fc02f06260064005801f004309044ba401f872206b409a8473002a13ec1b9848d11e23304476804104c617c42f782131099006627d83730016198c4a8854f002a007c14380210d3a1b944a7802f128a0c4c19382a911da0c2c4ba851700320bac04489b1023e25c2010c01f050e002c27d866312a2153c00a83730d221d2c02e863b0666091c4b88921020e063c4ba83130ac6145c010401f801613ec33189510a9e0e441b9878d09260ebc4b886e30dca041c6dd869112ea10942b18517003d02263cf80150016198c4a886810722206407c8313063a26c44a2407f87221562022c0f9008901ee14a82a1125d01c6265877e80ab0c9c001402786fa0d7425a802701460d2c342402d8c2a297200aca3b0012282c00a81b5159e24f401680710e45005600a805500f500a623585010a36076c0f7802909ca16b40e680b90126279c2c980ce80f724f400a8acf001201ac4da807b15c6002450583650ac501ee4da8a0b005a0904570812d0fe900560388015127a00b4072851d002e23ac12a8ae709fa174c40780ed15c100560168701127900060008014801b00040064031800200c203cc0010e6501de0008b5280eb00044f9407380022d1a033c001167d01960008b4e80bf0004598400980022b944ad800115ca310c5678ae70722147400489b500be0c9c40c8ae100ce24f2004c00115ca310c28e800900aa019401a405f80022b94281807315c6146c02f853280e7000403a89b515ca003c039851d00120196382806480eb000457281b918862b3a039c00115ca017c51d40718002198c572405f8cc601560008ae500aa017c004800100be24f457280550a060854573851d00ca31a406e860d010e2b74082880f089a13dc3a88a1d15bd01960008ae715ca140c10a8a7b15c214fc3a487510d9e01942548ae280cb000457384f30c66060c5728e9b1386113456f8add101e146415b405f80aa24f456789b50372017c000865f15c901560008acf15ca282c1b281b500ca2b8402a89b5064e158c28a8ae30dca041c32f8ae680ab00040328ae1159e282c0da893d15ca010c32f81cb00aa2b9a032c001159e282c0da893d07222b9432f8ae700aa282c56788190d021b1418980f9136a053c021405f80022b9428e839115ce140c10a8a7b00ce2b8440c805f09260c4c18e8749050e0a245648dbb154a019400c406780022b94281821515ce01c44da832700ce061a038cc6901c61832033c6e50e96270c082405580022b3c1c88ae5159201540a1831d0dca2b8c40c810715c1019628c8ade80c312dc4ba40538002289a021c053008601845aa8323144a37843aa867d005e298a030c001008601845ab8061008614742548b510c1a018e23084b316650186029806100c600041918de10eaa19f40178a6680c70c8c0308de10eaa19f401784a914be13f474884610966293a030c001144e016e02d84a91441016e363846109662862029cae30002014c5724021836a0e4427d8365005e042c01086e280a71474029860d08c212cc56a405389522b82021c00112b6003201ac00f12ea0f6c00789750016146c021800b001e25d428180710069013e0a982750c42013a021c1e3097e25c201ac4631d3500ce143856d05d5003e0078c610952010a007c93d001e310c005400f801e002c004851d006a387402989130bea00cc0cd86d109661d2c0f1858f0c6d014e005800912f1014627b854e801f244c0058c6d12a2145c1b0800f064601440d0803480a30d341a58391066a2c7402882871b761ba2028c39f04060cd41838309026a19346f281b0809b0004550404980022d5a01ec00114cd003e01e8c61001e24f201ec4a9001e00f4021c001042225ba01ec001127500b60008ae4801f244c005851d005a003c01a8e1d074a0bac1c8863503fe163c25981e2806b12a44b8402d8016310c4a8402580022be2007c00f12f1008e0008abe801f002c15a80098cbe0022005c00112ed00266fc8a43031a292c2ba850f030a147446e854d0aa6183c02485e90866279a001cb1300030004001809b00c500060008009000224f2004c4c700d626d2000c00b00020024007806b034d003e00480011072002e007800100ce00242c083870a1e0ec408e826b00120b8a000c4c7000201ac00584af00462674030806b046e1b9434884bb004a27bc4c684ef11fa03e4398402580d627aa011c00100ce003a005c009000201ac4e74001800200b40078025064602bc0058df9013a316c1b088d70a26042c09a84bb11ce008c25789751152147c2274025805a00040578034800300b400084af07ca002c13340018002241c257897507ca11ac00588d711aa08dc37286910111000600480530002002c4e7400f898e0024007805b004a014405780610b010096007803d004a02bc030403d804a010c02d803d095e003c03080a906da13b400485210bea311c2a7804d06461d3c3aa838b06861b2c33e82c50682077414380790cce17242e180d3133100f60308009007a260a02dc06b004b00940074043801e026c4fa400f801e010c262806f0cd5010e005828f001f010c030808f09da003c01a8217087900d60058009139d003e0058009001e002401a800b00c2023c01e86d5012100f63cf89c9095e0f144e540358016))) (q (ReplayFast.packedGroup 6 0x13c2a3400d94320d9433580010d2200344af8a8b14a2000c56b8b230ebe1464595801113b2031c190804b15da042c0ad8b2e8023000c000851d0e0a010c306846b00ae037c4dd400d8cd613ec0028a89149e000c2a78ad480170cb407a40078eae084400f800715da0d9c16d894f150e1d1458c4007800e0e4428180a10422007c5118819164a05541d0820701e1001e193801e800700ac1d1858d02d608bc14e827b000e00441be8037040a03bc01340018002002c0024001801a0004012803d000600b403a831704ae019400981b3000a014c57e83790a120ec401980f90295004e319800d002601341b48001004a00b403a803d02720c5c15380170352006200bc633001a004c0268369000200940168075007a000c18b82a7004601ec1cd8017003300b403a803d001a1a3c00e80530006004c02687490dde00cc57e8004802f0e540c186d704521e02009c001004a00b403a803d02720e540068317000a01cc0058519006a005a001c005001600340018001004a00b403a8317007a06e4010400d805a01d40068013000606e401e4013805a01d400a8005001a004c01e400d802a003418f8004801b0054002800b00060d9c0008025005a01d418d838d001a006402984fb05b6253c4cb83d5021e019437285b70be2021c34889a90cde01e407c848880330004012802d00ea000c18d838d000a002c00c80a5088e20640324019800a00f4005800306ce003401680750002009416d894f018e019437284cb0e3a1d2c03c87e0802f014c0058001004a029424e8383033a01140324001800a00f401f8053002e00e400c8399036601d40208001076e0d2c185807700de12cc02f404187e6006201fc1910033003401c80030cce00f40dc81b5003200fa009c1b300262bf40294039808200140068038808300140358074802f005c1988002802f001401e800d074a010402380750cce097403b80170085011e01e800b001a0c4c1b383a51436066403b4041807a002c1b3800d074a0cbc33380750ac600fa01cc0490072000c1b3866700aa00f450d803f84ba01da01cc039002a1a9c150800480730e6402482b50d76014c1bc8331076e0004002402980522cb201bc231012e021420a80f6802706cc01f8037002600e400281b90366039450a8a2d161d00de0d98013037200e42b08a1500062c3c28185d8802700e40dc81b30066010450a8003161e08441bf86131616021c32f81b9000a000c0d98a150eae2a0c2818b15006e1bbc3a886cf008e113423080130855011e74d8002808306cc331803f80a608442618064807300140dc81b3007e12ac01c403f8422014c50a80e5032d00e60328b0b1886288201ac0ff03662442019c00500ce00cc23080348067019c01986c7166d00d6016803109922c6a019c02d098600c2017c707000900b60358004805312cc01484b7010100a603684a91651006600c80291452140c0318e908053006402d80190a06007c00a8323005200b402384411d22185c34f8461040100b63ab8015005a174c2ea84a90bea0c8c59b8a9b125205dc6c68335088100b62818c4a8053140c6258030803f318401c80308033145c0c1805300ea0034024863306ce005c6e585a3019a139c03380650326103c0394017801a0e943338015002e12a40324017801a01241b383910306037424e811d18d2019c03c85d3009a327404386ef079a1d441a282b901e5003e28e89c28017003402440059226002c007802d003223b4005800f000a00a400b8979005e13fc27e8965003e25c200bc017001d00be0148c39001500a600786630015007e33981191241003e007897512a20e4400c88ed000a002c01a88ff1cce1dec4bc865f04ba00a4041400f801614744a88391003223b4002800f11fe399c3bd89790a02256200cc0610016007c4a88019005b310c47f4019805e251409c8395003e254400c8979000a002c0d984fb005a05b2017c00b003e2544331825c803f002c00c8979000a06e4190802f128a040c4b8862103c204d400f402f800a0c840dc801912f2008609c801f8bea00ca00cc95b0015005e00b800a800b00540178015001600644768c3b18c2254447f80050016005400c88ed1876254400f851d0a02197c1c081d90c9218143018175125e25c44a284a9063a25d4297844d00422484080896a8043002c32f851d007e17044b280b9007625aa00cc01f0be20054005801911fe310c1bf8951064e008401989790c0a130c4b8403386ce061c08580710dc900861938391001604d409c813b128a25d4310817503c225e440c89708033018400f80150016130c4b88605048200644bc4005800a25e200fc015003e00cc4a8401f801600540208979074a008400f40418a02051200fc391002a002c1b3800511fe318447683270ac6206400f89748067002c61d88ed0a3a198c261870512e100be005802f12a2198c2b0402f80160e94010c02111da318473340218372244a00fc12512e100161c883730042007c1d786e50d221b8c6dd84fb0f1a00bc4ba851711e201fc0d68493000900be1b983af0dca002c083849312e100861c8877a803f13ec1b98015003e1a443a5805d0cde098c31d8087048e03e42f885b707c2248200fc01507220e9400c818b0d3a1b9400f802f12e20c4c01081ad035e04d405e804119821a0407c89b10065) (q (ReplayFast.packedGroup 4 0xc000800f00d600c2001c4c900062c04017800080070014001895b0001000e00380030cd62ccc5578a4f016a2c82003c0030cd600041438009155e2ccc1c7828906ce2a243ab8007143100260098287000619ac000844d08be2abc0198b210512147454480090cbe14041c2801b0c922bb452785c70b8200ec05c8029165a32841df8014801300043ab8a1906ca000c557838f0cd62ccc003c00d0016079c1218aec800719ac0008a4f0746002400181c912ba117c59980070066014400a4003800a2c8450c80090002000c22f8011011a00ca008c0010012117c50c801109f200ca008ca19149e1464335800310921a3c6dd8423017a1a5436780010012117c008844d0746147459980330cbe14040ec807d081e10b432d8659069a00542db85910bbe190c0b985f1165201a435f8aec802300242268001000619ac27d800508be00cc59085bb0312023437e4009800a002401980010a3a078a004c003000219ac46e8059166613dc008800111ba2ccc527866b0a0602842a7800880272374000401191e62862006c66b16661dec56a400380062a2400087570009000e1d180010a3a19ac50c80030cbe060403e8a2b14e2003437286910ebe1c14543400d8cd608da001c00d0dca00145278a1906ca19ac28a8a89000637340018043158a) (ReplayFast.packedGroup 0 0x500de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22155 : (runProg 6 (evenMask 217) (s22155,get4 s22155 0) p22155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h44 h56 h60 h64 h68 h79 h80 h84 h98 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22155 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4212 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z960 u20 20),(R (R (R Z5069 u56 56) u79 79) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1832 44),(R Z6490 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2989⟩,⟨⟨(R u65 Z227 65),Z4527,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R (R Z5450 u56 56) u120 120),Z1198,Z1198⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z7201 u64 64) u80 80),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3375⟩,⟨⟨Z472,(R (R Z4769 u8 8) u79 79),Z472,Z472⟩,⟨Z1396,(R (R Z5713 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2358 109),(R Z7464 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4909,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z6130 u98 98),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),(R Z7647 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4330,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1032 68) 84),(R (R Z5174 u56 56) u120 120),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1937,Z6654,Z1937,Z1937⟩,(R u127 Z3044 127)⟩,⟨⟨Z284,Z4602,Z284,Z284⟩,⟨(R u84 Z1244 84),(R (R Z5499 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2239 u108 108),(R Z7293 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3464⟩,⟨⟨Z502,(R (R (R Z4809 u8 8) u56 56) u120 120),Z502,Z502⟩,⟨Z1425,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1425,Z1425⟩,⟨Z2435,Z7495,Z2435,Z2435⟩,Z3759⟩,⟨⟨(R Z720 u80 80),Z4956,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6258,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u84 Z2664 84),(R Z7786 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4378,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1105,Z1105⟩,⟨(R Z1976 u98 98),Z6987,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3199⟩,⟨⟨Z320,Z4666,Z320,Z320⟩,⟨Z1327,(R (R Z5582 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 Z2257 44),(R Z7400 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3531⟩,⟨⟨Z530,(R Z4839 u8 8),Z530,Z530⟩,⟨(R u29 Z1468 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),Z7514,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3854⟩,⟨⟨Z790,Z5000,Z790,Z790⟩,⟨(R Z1658 u80 80),(R Z6319 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2769,Z4099⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4426,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1146,(R Z5298 u79 79),Z1146,Z1146⟩,⟨Z2074,(R Z7085 u98 98),Z2074,Z2074⟩,(R u127 Z3294 127)⟩,⟨⟨(R u68 Z391 68),(R Z4741 u8 8),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1354,(R (R Z5634 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z7431 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3613⟩,⟨⟨(R Z564 u79 79),(R (R Z4868 u8 8) u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1501 29),Z6046,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z7537,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3978 u8 8)⟩,⟨⟨(R Z906 u20 20),(R Z5029 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1791,Z6402,Z1791,Z1791⟩,(R u127 Z2831 127),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4227 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R (R Z5111 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u68 Z1854 68),(R Z6534 u98 98),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2993 u124 124)⟩,⟨⟨Z255,(R (R Z4539 u56 56) u120 120),Z255,Z255⟩,⟨Z1203,(R (R Z5469 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2187 u98 98),Z7206,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3418⟩,⟨⟨Z481,(R (R Z4774 u8 8) u79 79),Z481,Z481⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,⟨(R u109 Z2362 109),(R Z7477 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3677⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4914,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1552,Z6150,Z1552,Z1552⟩,⟨(R u49 Z2591 49),Z7680,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4338 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5188 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1946,(R Z6686 u64 64),Z1946,Z1946⟩,(R u60 Z3061 60)⟩,⟨⟨Z289,(R (R Z4608 u56 56) u120 120),Z289,Z289⟩,⟨(R u93 Z1281 93),(R Z5534 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7308,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3488⟩,⟨⟨Z506,(R (R Z4818 u8 8) u103 103),Z506,Z506⟩,⟨(R Z1434 u20 20),(R (R Z5770 u56 56) u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2459 u64 64),(R Z7500 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3773⟩,⟨⟨Z745,(R Z4971 u103 103),Z745,Z745⟩,⟨Z1627,(R Z6294 u80 80),Z1627,Z1627⟩,⟨(R u49 Z2700 49),Z7844,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4071⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4388,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R (R Z5264 u56 56) u79 79) u120 120),Z1114,Z1114⟩,⟨Z1996,Z7054,Z1996,Z1996⟩,(R Z3208 u125 125)⟩,⟨⟨Z329,(R (R Z4694 u56 56) u120 120),Z329,Z329⟩,⟨Z1333,(R (R Z5594 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7405 u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3547⟩,⟨⟨Z536,(R Z4850 u8 8),Z536,Z536⟩,⟨(R u93 Z1484 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z7520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3873⟩,⟨⟨(R Z803 u8 8),Z5005,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6338 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2779,(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4443,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1154,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z7091,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R Z4745 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z7436 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R u44 Z572 44),(R (R Z4876 u8 8) u103 103),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1505 29),(R Z6062 u98 98),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z7542,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3984 u8 8) u79 79)⟩,⟨⟨(R u84 Z921 84),Z5037,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1814 u103 103),Z6426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2927 113),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4238 u56 56) u79 79) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z5141,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1905 109),(R Z6554 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2997⟩,⟨⟨(R Z269 u8 8),(R Z4560 u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1229,(R (R Z5477 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u44 Z2196 44),Z7212,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3452⟩,⟨⟨Z489,(R (R Z4779 u8 8) u79 79),Z489,Z489⟩,⟨Z1412,Z5741,Z1412,Z1412⟩,⟨(R u45 Z2384 45),(R Z7484 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3689⟩,⟨⟨Z684,(R Z4925 u79 79),Z684,Z684⟩,⟨(R u29 Z1556 29),(R Z6194 u98 98),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),(R Z7726 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R (R Z4035 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z5224 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1950,(R Z6944 u80 80),Z1950,Z1950⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z294,(R (R (R Z4634 u56 56) u103 103) u120 120),Z294,Z294⟩,⟨(R u93 Z1293 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2249 44),Z7312,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3496⟩,⟨⟨Z510,(R Z4826 u8 8),Z510,Z510⟩,⟨(R u84 Z1444 84),(R (R Z5779 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7504,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3800⟩,⟨⟨Z750,Z4981,Z750,Z750⟩,⟨(R Z1631 u64 64),(R Z6307 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u113 Z2719 113),Z4079⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z5275 u79 79),Z1131,Z1131⟩,⟨Z2032,(R Z7074 u80 80),Z2032,Z2032⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z349 u103 103),(R (R Z4714 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,Z5606,Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R Z7411 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3574⟩,⟨⟨Z547,(R (R (R Z4855 u8 8) u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R Z7525 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5013 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R Z6362 u98 98),Z1723,Z1723⟩,(R Z2783 u120 120),(R Z4122 u79 79)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4462,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1167,Z5433,Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z7164,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3323⟩,⟨⟨(R u65 Z440 65),(R (R Z4751 u8 8) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5676 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u45 Z2334 45),(R Z7442 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3635⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1509 29),Z6082,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z7553,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3996 u8 8)⟩,⟨⟨Z927,Z5045,Z927,Z927⟩,⟨Z1819,(R Z6454 u98 98),Z1819,Z1819⟩,Z2946,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),(R (R Z5153 u56 56) u120 120),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1924,Z6586,Z1924,Z1924⟩,(R u127 Z3037 127)⟩,⟨⟨Z277,(R Z4590 u103 103),Z277,Z277⟩,⟨Z1235,(R Z5486 u103 103),Z1235,Z1235⟩,⟨Z2235,Z7284,Z2235,Z2235⟩,Z3458⟩,⟨⟨Z496,(R Z4802 u8 8),Z496,Z496⟩,⟨(R u60 Z1417 60),Z5754,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2397 45),Z7490,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3739⟩,⟨⟨Z696,(R Z4931 u79 79),Z696,Z696⟩,⟨(R u93 Z1580 93),Z6218,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7742 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4356 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1091,Z1091⟩,⟨(R Z1972 u98 98),Z6951,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z3181 u64 64)⟩,⟨⟨Z298,Z4654,Z298,Z298⟩,⟨Z1315,(R (R Z5568 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u44 Z2253 44),(R Z7319 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3503⟩,⟨⟨Z518,(R (R Z4830 u8 8) u103 103),Z518,Z518⟩,⟨Z1451,Z5800,Z1451,Z1451⟩,⟨(R (R Z2487 u80 80) u108 108),Z7510,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3821⟩,⟨⟨Z783,Z4991,Z783,Z783⟩,⟨Z1654,(R Z6314 u80 80),Z1654,Z1654⟩,Z2743,Z4088⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4408 u56 56) u120 120),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1142,(R (R Z5286 u79 79) u103 103),Z1142,Z1142⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z7081 u64 64) u80 80),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u68 Z380 68),(R Z4736 u8 8),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1349,Z5618,Z1349,Z1349⟩,⟨(R u109 Z2318 109),(R Z7421 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨(R Z560 u79 79),(R Z4862 u8 8),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1494 93),Z5935,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R (R Z7530 u64 64) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3923⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5019,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6371,Z1737,Z1737⟩,(R (R Z2809 u56 56) u63 63),Z4136⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4506,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,Z5437,Z1187,Z1187⟩,⟨(R u44 Z2150 44),(R (R Z7192 u80 80) u98 98),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3335⟩,⟨⟨Z459,(R Z4758 u8 8),Z459,Z459⟩,⟨Z1381,(R (R Z5698 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2338 45),(R (R (R Z7452 u64 64) u80 80) u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3642⟩,⟨⟨(R u68 Z599 68),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1529 93),(R Z6110 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),Z7559,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4008 u8 8)⟩,⟨⟨Z953,(R Z5061 u79 79),Z953,Z953⟩,⟨Z1824,Z6474,Z1824,Z1824⟩,Z2965,(R Z4200 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4219 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),(R Z5071 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1835 44),(R Z6494 u98 98),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2990⟩,⟨⟨(R u65 Z233 65),Z4531,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,(R (R Z5460 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z2184 u98 98) u108 108),Z7202,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3378⟩,⟨⟨Z475,(R (R Z4770 u8 8) u79 79),Z475,Z475⟩,⟨Z1402,Z5720,Z1402,Z1402⟩,⟨(R u109 Z2359 109),(R Z7466 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3671⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4910,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6134,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),Z7655,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z5176,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1940,Z6658,Z1940,Z1940⟩,(R Z3049 u124 124)⟩,⟨⟨Z285,Z4604,Z285,Z285⟩,⟨(R Z1251 u120 120),(R (R Z5504 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2240 u108 108),(R Z7296 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3467⟩,⟨⟨Z503,(R Z4811 u8 8),Z503,Z503⟩,⟨(R u60 Z1426 60),(R Z5766 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2440 44),Z7497,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3762⟩,⟨⟨(R Z721 u80 80),Z4957,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6274,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u84 Z2670 84),Z7789,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z4064⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4382,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R Z5258 u79 79),Z1107,Z1107⟩,⟨Z1983,Z7029,Z1983,Z1983⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z322 u8 8),(R (R Z4678 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1328,Z5587,Z1328,Z1328⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7401 u80 80) u98 98),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3540⟩,⟨⟨Z531,(R Z4842 u8 8),Z531,Z531⟩,⟨(R u29 Z1473 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z7516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩,⟨⟨Z793,Z5002,Z793,Z793⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6326 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2770,Z4102⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4427,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1147,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1147,Z1147⟩,⟨(R (R Z2079 u103 103) u120 120),Z7086,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u68 Z392 68),(R Z4742 u8 8),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1355,(R (R Z5639 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R Z7432 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3614⟩,⟨⟨Z565,(R Z4869 u8 8),Z565,Z565⟩,⟨(R u29 Z1502 29),Z6050,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R Z7538 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3980 u8 8)⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5032 u56 56) u103 103) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,(R Z6410 u98 98),Z1799,Z1799⟩,(R (R Z2836 u103 103) u120 120),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4231 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z5123 u56 56) u120 120),Z979,Z979⟩,⟨(R u68 Z1863 68),(R Z6538 u98 98),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2994 u124 124)⟩,⟨⟨Z265,Z4546,Z265,Z265⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5471,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2188 u98 98) u108 108),Z7207,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3422⟩,⟨⟨Z483,(R (R Z4775 u8 8) u79 79),Z483,Z483⟩,⟨Z1409,(R (R Z5734 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u109 Z2363 109),(R Z7480 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3680⟩,⟨⟨Z671,Z4916,Z671,Z671⟩,⟨Z1553,Z6154,Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R Z7681 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4339 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u29 Z1044 29),(R Z5212 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,Z6887,Z1947,Z1947⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z291,Z4614,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5535,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2246 44),Z7309,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3489⟩,⟨⟨Z507,(R Z4819 u8 8),Z507,Z507⟩,⟨Z1440,Z5772,Z1440,Z1440⟩,⟨Z2469,Z7501,Z2469,Z2469⟩,Z3793⟩,⟨⟨Z746,(R (R Z4975 u56 56) u120 120),Z746,Z746⟩,⟨(R Z1628 u64 64),(R Z6298 u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2708 113),Z7846,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4390 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,(R (R Z5269 u79 79) u103 103),Z1119,Z1119⟩,⟨Z2001,(R Z7068 u80 80),Z2001,Z2001⟩,(R Z3209 u125 125)⟩,⟨⟨Z332,(R (R Z4695 u56 56) u120 120),Z332,Z332⟩,⟨Z1335,Z5601,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z7406 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3566⟩,⟨⟨Z537,(R (R Z4851 u8 8) u103 103),Z537,Z537⟩,⟨(R u93 Z1485 93),Z5838,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z7521 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3874⟩,⟨⟨Z830,Z5006,Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6346 u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2780,(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4450,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1155,Z5422,Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z7092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3319⟩,⟨⟨(R u1 Z414 1),(R Z4746 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1359,(R (R Z5659 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u45 Z2331 45),(R Z7438 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R u44 Z575 44),(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1506 29),Z6066,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z7543,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3990 u8 8)⟩,⟨⟨(R u84 Z922 84),(R (R Z5038 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,(R u113 Z2934 113),(R (R Z4174 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4239 u56 56) u79 79) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z5143,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u109 Z1906 109),Z6570,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z270 u8 8),Z4572,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1230,Z5479,Z1230,Z1230⟩,⟨(R u44 Z2197 44),Z7235,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3454⟩,⟨⟨Z491,(R (R (R (R Z4780 u8 8) u56 56) u79 79) u120 120),Z491,Z491⟩,⟨Z1413,(R (R Z5743 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2386 45),(R (R Z7485 u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩,⟨⟨Z692,(R Z4926 u79 79),Z692,Z692⟩,⟨(R u29 Z1564 29),Z6198,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R Z7733 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R (R Z4036 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,(R (R Z6945 u64 64) u80 80),Z1954,Z1954⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z295,(R (R (R Z4635 u56 56) u103 103) u120 120),Z295,Z295⟩,⟨Z1304,(R Z5560 u103 103),Z1304,Z1304⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7314,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3498⟩,⟨⟨Z511,(R Z4827 u8 8),Z511,Z511⟩,⟨Z1445,(R (R Z5784 u56 56) u120 120),Z1445,Z1445⟩,⟨(R (R Z2484 u80 80) u108 108),Z7506,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3811⟩,⟨⟨Z778,Z4986,Z778,Z778⟩,⟨(R Z1632 u64 64),(R (R Z6309 u80 80) u98 98),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u113 Z2720 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4404,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R Z5279 u79 79),Z1133,Z1133⟩,⟨Z2035,(R Z7077 u80 80),Z2035,Z2035⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4715 u56 56) u120 120),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1344,(R Z5609 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2314 109),(R Z7415 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨Z548,(R Z4859 u8 8),Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z7526 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5015,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,Z6366,Z1733,Z1733⟩,(R Z2784 u120 120),Z4130⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4463,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1169,Z5434,Z1169,Z1169⟩,⟨Z2136,Z7165,Z2136,Z2136⟩,Z3325⟩,⟨⟨(R u65 Z446 65),(R Z4753 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2335 45),(R (R Z7443 u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3637⟩,⟨⟨(R u44 Z584 44),(R Z4889 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1510 29),Z6086,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z7555,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3998 u8 8)⟩,⟨⟨Z928,(R (R Z5047 u56 56) u120 120),Z928,Z928⟩,⟨(R u44 Z1820 44),Z6458,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u60 Z2958 60),(R Z4195 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R Z5157 u103 103),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1931,Z6606,Z1931,Z1931⟩,(R u127 Z3038 127)⟩,⟨⟨Z281,(R Z4592 u103 103),Z281,Z281⟩,⟨(R u84 Z1238 84),(R (R Z5490 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2236 u108 108),Z7285,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3460⟩,⟨⟨Z497,(R Z4803 u8 8),Z497,Z497⟩,⟨Z1419,(R (R Z5757 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2409 109),(R Z7491 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3741⟩,⟨⟨Z714,(R Z4932 u79 79),Z714,Z714⟩,⟨(R u93 Z1581 93),(R Z6235 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R (R Z7758 u64 64) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4362,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1095,Z1095⟩,⟨(R Z1973 u98 98),Z6953,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z3182 u64 64)⟩,⟨⟨Z299,(R (R Z4657 u56 56) u120 120),Z299,Z299⟩,⟨Z1321,Z5572,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7390,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3505⟩,⟨⟨Z519,(R Z4833 u8 8),Z519,Z519⟩,⟨(R u84 Z1453 84),(R (R Z5803 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2491 49),(R Z7511 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3823⟩,⟨⟨Z784,Z4992,Z784,Z784⟩,⟨(R Z1655 u80 80),(R Z6315 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2754,Z4094⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4414,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1143,(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),Z1143,Z1143⟩,⟨Z2067,Z7082,Z2067,Z2067⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z383,(R Z4737 u8 8),Z383,Z383⟩,⟨Z1351,Z5619,Z1351,Z1351⟩,⟨(R u109 Z2319 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3593⟩,⟨⟨(R Z561 u79 79),(R Z4863 u8 8),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z7531,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3974 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5022,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z6378,Z1770,Z1770⟩,(R Z2810 u56 56),Z4138⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4516,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1195,(R (R Z5439 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u44 Z2151 44),(R Z7197 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3337⟩,⟨⟨Z462,(R Z4761 u8 8),Z462,Z462⟩,⟨Z1383,(R (R Z5703 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2339 45),(R Z7459 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3644⟩,⟨⟨(R u68 Z605 68),(R Z4904 u79 79),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1530 93),Z6114,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),(R Z7565 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4010 u8 8)⟩,⟨⟨Z954,(R Z5062 u79 79),Z954,Z954⟩,⟨(R u44 Z1826 44),Z6478,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2978,(R Z4202 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4220 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),Z5093,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1850,Z6502,Z1850,Z1850⟩,Z2991⟩,⟨⟨Z244,Z4534,Z244,Z244⟩,⟨Z1200,Z5464,Z1200,Z1200⟩,⟨(R Z2185 u108 108),Z7203,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385⟩,⟨⟨Z477,(R (R Z4772 u8 8) u79 79),Z477,Z477⟩,⟨Z1406,(R (R Z5721 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R (R Z7467 u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4911,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z6138,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),Z7673,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4018 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R u68 Z1035 68) 84),(R (R Z5179 u56 56) u120 120),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1943,Z6674,Z1943,Z1943⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z287,(R (R Z4606 u56 56) u120 120),Z287,Z287⟩,⟨Z1254,(R (R Z5517 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2241,(R Z7305 u80 80),Z2241,Z2241⟩,Z3469⟩,⟨⟨Z504,(R Z4816 u8 8),Z504,Z504⟩,⟨(R u60 Z1429 60),Z5768,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2442 44),Z7498,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3763⟩,⟨⟨Z722,Z4959,Z722,Z722⟩,⟨Z1606,Z6278,Z1606,Z1606⟩,⟨(R (R Z2675 u120 120) u124 124),Z7810,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4066⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4384,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R Z5260 u79 79) u103 103),Z1108,Z1108⟩,⟨Z1984,(R Z7035 u64 64),Z1984,Z1984⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z323 u8 8),(R (R Z4679 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,Z5588,Z1329,Z1329⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7402 u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3545⟩,⟨⟨Z533,(R (R (R Z4845 u8 8) u56 56) u120 120),Z533,Z533⟩,⟨(R u29 Z1477 29),(R Z5823 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z7517,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩,⟨⟨Z796,Z5003,Z796,Z796⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6330 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2777,Z4104⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4432,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1148,(R Z5301 u79 79),Z1148,Z1148⟩,⟨(R (R Z2080 u103 103) u120 120),Z7087,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3306⟩,⟨⟨Z395,(R (R Z4743 u8 8) u103 103),Z395,Z395⟩,⟨Z1356,(R (R Z5643 u56 56) u120 120),Z1356,Z1356⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7433 u64 64) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3615⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1503 29),Z6054,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z7540,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3982 u8 8) u79 79)⟩,⟨⟨Z908,(R Z5034 u103 103),Z908,Z908⟩,⟨Z1800,Z6414,Z1800,Z1800⟩,(R u49 Z2902 49),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4234 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z5133,Z980,Z980⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6546 u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z2995 u124 124)⟩,⟨⟨Z267,Z4556,Z267,Z267⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5473 u103 103),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2189,Z7209,Z2189,Z2189⟩,Z3427⟩,⟨⟨Z486,(R (R (R Z4776 u8 8) u79 79) u103 103),Z486,Z486⟩,⟨Z1410,Z5736,Z1410,Z1410⟩,⟨(R u109 Z2364 109),(R Z7481 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3682⟩,⟨⟨Z682,(R (R Z4917 u56 56) u120 120),Z682,Z682⟩,⟨(R u29 Z1554 29),Z6178,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),Z7724,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4033 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4340 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1065,(R Z5216 u79 79),Z1065,Z1065⟩,⟨Z1948,Z6914,Z1948,Z1948⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z292,Z4615,Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2247 44),(R Z7310 u98 98),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3491⟩,⟨⟨Z508,(R Z4820 u8 8),Z508,Z508⟩,⟨(R u84 Z1441 84),(R (R Z5775 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2475,(R Z7502 u98 98),Z2475,Z2475⟩,Z3794⟩,⟨⟨Z747,Z4979,Z747,Z747⟩,⟨(R Z1629 u64 64),(R Z6302 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2713 113),(R Z7847 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4392 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,(R Z5271 u79 79),Z1120,Z1120⟩,⟨Z2030,(R Z7069 u80 80),Z2030,Z2030⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z347 u79 79),(R (R Z4696 u56 56) u120 120),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1336,Z5603,Z1336,Z1336⟩,⟨(R u45 Z2299 45),(R Z7409 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3569⟩,⟨⟨Z541,(R Z4852 u8 8),Z541,Z541⟩,⟨(R u93 Z1486 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z7522 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5007,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2781 u120 120),Z4114⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4454 u56 56) u120 120),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1158,(R Z5423 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2116 109),Z7093,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3320⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1360,(R (R Z5668 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R Z7439 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3632⟩,⟨⟨Z577,(R Z4883 u8 8),Z577,Z577⟩,⟨(R u29 Z1507 29),Z6070,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z7544,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3992 u8 8)⟩,⟨⟨(R u84 Z924 84),Z5042,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1817 u103 103),Z6434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2939 113),(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4246 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R (R Z5144 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1917 109),Z6578,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2999⟩,⟨⟨Z275,(R (R Z4575 u56 56) u120 120),Z275,Z275⟩,⟨(R u84 Z1232 84),(R Z5483 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2198 44),Z7243,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3455⟩,⟨⟨Z492,(R Z4799 u8 8),Z492,Z492⟩,⟨Z1414,(R (R Z5748 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2393 45),(R (R Z7487 u64 64) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3733⟩,⟨⟨Z694,(R Z4927 u79 79),Z694,Z694⟩,⟨(R u29 Z1565 29),Z6202,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),(R Z7735 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4354 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z5228 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z6948,Z1966,Z1966⟩,Z3158⟩,⟨⟨Z296,(R Z4642 u103 103),Z296,Z296⟩,⟨Z1307,(R Z5561 u103 103),Z1307,Z1307⟩,⟨(R u44 Z2251 44),Z7316,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3500⟩,⟨⟨Z512,(R Z4828 u8 8),Z512,Z512⟩,⟨(R u84 Z1447 84),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2485 u80 80),Z7508,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3813⟩,⟨⟨Z780,(R (R Z4987 u56 56) u120 120),Z780,Z780⟩,⟨Z1645,(R (R Z6310 u80 80) u98 98),Z1645,Z1645⟩,(R Z2731 u125 125),Z4083⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4405 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R Z5280 u79 79),Z1138,Z1138⟩,⟨Z2041,(R Z7078 u80 80),Z2041,Z2041⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4733 u8 8),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1345,(R (R Z5613 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u109 Z2315 109),(R Z7418 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3582⟩,⟨⟨Z558,(R (R Z4860 u8 8) u103 103),Z558,Z558⟩,⟨(R u93 Z1491 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R Z7528 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6369,Z1735,Z1735⟩,(R Z2786 u120 120),Z4132⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨Z1181,(R Z5435 u103 103),Z1181,Z1181⟩,⟨(R u44 Z2138 44),(R Z7188 u80 80),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3326⟩,⟨⟨(R u65 Z447 65),(R Z4754 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5689 u56 56) u120 120),Z1377,Z1377⟩,⟨(R u45 Z2336 45),(R (R Z7450 u80 80) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3639⟩,⟨⟨(R u68 Z593 68),(R (R (R Z4890 u8 8) u56 56) u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1527 93),Z6090,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),(R Z7556 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4006 u8 8)⟩,⟨⟨Z934,(R (R Z5052 u56 56) u120 120),Z934,Z934⟩,⟨Z1821,Z6462,Z1821,Z1821⟩,(R u60 Z2959 60),(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4322,Z35,Z35⟩,⟨(R u84 (R u68 Z1029 68) 84),(R (R Z5161 u56 56) u120 120),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1934,Z6610,Z1934,Z1934⟩,(R u127 Z3042 127)⟩,⟨⟨Z282,Z4595,Z282,Z282⟩,⟨(R u84 Z1239 84),Z5492,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2237 u108 108),(R Z7286 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3462⟩,⟨⟨Z498,(R Z4804 u8 8),Z498,Z498⟩,⟨(R u60 Z1420 60),(R Z5762 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7492,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3756⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4933 u56 56) u79 79) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6242,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2628,(R Z7761 u98 98),Z2628,Z2628⟩,(R Z4055 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4370,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,(R Z5248 u79 79),Z1096,Z1096⟩,⟨Z1974,Z6956,Z1974,Z1974⟩,Z3183⟩,⟨⟨Z300,(R (R Z4658 u56 56) u120 120),Z300,Z300⟩,⟨Z1322,(R (R Z5573 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u44 Z2255 44),(R Z7398 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3506⟩,⟨⟨Z522,(R (R (R Z4834 u8 8) u56 56) u120 120),Z522,Z522⟩,⟨(R u84 Z1456 84),Z5805,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2493 49),(R Z7512 u98 98),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3825⟩,⟨⟨Z787,Z4997,Z787,Z787⟩,⟨(R Z1656 u80 80),(R Z6317 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2757 u56 56),Z4095⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4422,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1144,(R Z5292 u79 79),Z1144,Z1144⟩,⟨Z2069,Z7083,Z2069,Z2069⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u68 Z385 68),(R Z4739 u8 8),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1352,(R (R Z5621 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2321 109),(R Z7429 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3595⟩,⟨⟨Z562,(R (R (R Z4864 u8 8) u56 56) u120 120),Z562,Z562⟩,⟨(R (R u93 Z1499 93) u125 125),Z6034,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),Z7533,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3975 u8 8)⟩,⟨⟨Z883,Z5023,Z883,Z883⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,(R (R Z2812 u56 56) u63 63),Z4146⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4520,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z5441,Z1196,Z1196⟩,⟨(R u44 Z2152 44),(R Z7199 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3339⟩,⟨⟨Z466,(R Z4763 u8 8),Z466,Z466⟩,⟨Z1390,(R Z5709 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2356 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3645⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4906,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6118,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),Z7625,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4012 u8 8)⟩,⟨⟨(R Z957 u20 20),(R Z5066 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1829 44),Z6482,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2979,(R Z4206 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4226 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),Z5104,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u68 Z1851 68),Z6514,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2992⟩,⟨⟨Z247,(R (R Z4538 u56 56) u120 120),Z247,Z247⟩,⟨Z1201,Z5466,Z1201,Z1201⟩,⟨(R (R Z2186 u98 98) u108 108),Z7204,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3417⟩,⟨⟨Z478,(R (R Z4773 u8 8) u79 79),Z478,Z478⟩,⟨Z1407,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2361 109),(R Z7476 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4912,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z6146,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2590 49),Z7679,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1037 84),(R (R Z5183 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1945,Z6682,Z1945,Z1945⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z288,(R (R Z4607 u56 56) u120 120),Z288,Z288⟩,⟨(R u29 Z1255 29),Z5527,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2243 44),Z7307,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3470⟩,⟨⟨Z505,(R Z4817 u8 8),Z505,Z505⟩,⟨(R u60 Z1432 60),Z5769,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2453 44),Z7499,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3764⟩,⟨⟨Z729,(R (R Z4962 u56 56) u120 120),Z729,Z729⟩,⟨Z1623,Z6286,Z1623,Z1623⟩,⟨(R u49 Z2682 49),Z7835,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4070⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4386,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1111,(R Z5263 u79 79),Z1111,Z1111⟩,⟨Z1987,Z7039,Z1987,Z1987⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z325 u8 8),Z4687,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1330,Z5593,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7403 u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3546⟩,⟨⟨Z534,(R Z4849 u8 8),Z534,Z534⟩,⟨(R u29 Z1483 29),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z7518,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3868⟩,⟨⟨(R Z802 u8 8),(R Z5004 u103 103),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6337 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2778,(R (R Z4105 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4442,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1149,(R (R (R Z5303 u56 56) u79 79) u120 120),Z1149,Z1149⟩,⟨(R (R Z2081 u103 103) u120 120),Z7089,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z406,(R Z4744 u8 8),Z406,Z406⟩,⟨Z1357,(R (R Z5648 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2329,(R (R Z7434 u80 80) u98 98),Z2329,Z2329⟩,Z3618⟩,⟨⟨Z571,(R Z4874 u8 8),Z571,Z571⟩,⟨(R u29 Z1504 29),Z6058,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z7541,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3983 u8 8) u79 79)⟩,⟨⟨(R u84 Z920 84),Z5036,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1813 u103 103),Z6418,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2921 113),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4236 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R (R Z5134 u56 56) u120 120),Z988,Z988⟩,⟨(R u45 Z1873 45),(R Z6550 u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z268 u8 8),(R Z4558 u103 103),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1228 84),Z5474,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u44 Z2193 44),Z7210,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3451⟩,⟨⟨Z488,(R (R Z4777 u8 8) u79 79),Z488,Z488⟩,⟨Z1411,(R (R Z5739 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u109 Z2365 109),(R (R Z7482 u64 64) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3684⟩,⟨⟨Z683,Z4919,Z683,Z683⟩,⟨(R u29 Z1555 29),Z6186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),Z7725,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R (R Z4034 u8 8) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4343,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1070 93),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R Z6941 u80 80),Z1949,Z1949⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z293,(R Z4623 u103 103),Z293,Z293⟩,⟨(R u93 Z1292 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7311,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3495⟩,⟨⟨Z509,(R (R (R Z4822 u8 8) u56 56) u120 120),Z509,Z509⟩,⟨Z1442,Z5777,Z1442,Z1442⟩,⟨(R Z2482 u108 108),Z7503,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3799⟩,⟨⟨Z748,Z4980,Z748,Z748⟩,⟨(R Z1630 u64 64),(R Z6306 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2714 113),Z4078⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4401,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R (R Z5273 u56 56) u79 79) u120 120),Z1127,Z1127⟩,⟨Z2031,(R Z7070 u80 80),Z2031,Z2031⟩,(R u127 Z3244 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4702,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1337,(R (R Z5604 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u45 Z2312 45),(R (R Z7410 u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3572⟩,⟨⟨Z542,(R Z4854 u8 8),Z542,Z542⟩,⟨(R u93 Z1487 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R Z7523 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5008 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6354,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2782 u120 120),Z4115⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R (R Z4455 u56 56) u120 120),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1160,(R (R Z5427 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R Z7094 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3321⟩,⟨⟨(R u65 Z434 65),(R Z4749 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5675,Z1368,Z1368⟩,⟨(R u45 Z2333 45),(R Z7441 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3633⟩,⟨⟨(R u44 Z578 44),(R Z4884 u8 8),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1508 29),Z6078,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),(R Z7545 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3994 u8 8)⟩,⟨⟨Z926,(R (R Z5043 u56 56) u120 120),Z926,Z926⟩,⟨Z1818,Z6450,Z1818,Z1818⟩,(R Z2942 u125 125),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4314,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R Z5149 u103 103),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R Z1920 u103 103),Z6582,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z276,(R (R Z4576 u56 56) u120 120),Z276,Z276⟩,⟨(R u84 Z1233 84),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2209,Z7245,Z2209,Z2209⟩,Z3456⟩,⟨⟨Z495,(R Z4800 u8 8),Z495,Z495⟩,⟨Z1416,(R Z5753 u103 103),Z1416,Z1416⟩,⟨(R u45 Z2395 45),Z7489,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3735⟩,⟨⟨Z695,(R Z4930 u79 79),Z695,Z695⟩,⟨(R u29 Z1567 29),Z6214,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R (R Z7740 u64 64) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4355 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z5230 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u98 98),Z6950,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z3180 u64 64)⟩,⟨⟨Z297,(R Z4643 u103 103),Z297,Z297⟩,⟨Z1311,Z5567,Z1311,Z1311⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7318,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3501⟩,⟨⟨Z513,(R Z4829 u8 8),Z513,Z513⟩,⟨(R u84 Z1450 84),(R (R Z5798 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7509,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3818⟩,⟨⟨Z781,Z4989,Z781,Z781⟩,⟨(R Z1653 u80 80),(R (R Z6311 u80 80) u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2734,Z4084⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4406 u56 56) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1140,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1140,Z1140⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7080 u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4734 u8 8) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1346,Z5615,Z1346,Z1346⟩,⟨(R u109 Z2317 109),(R Z7419 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩,⟨⟨(R Z559 u79 79),(R Z4861 u8 8),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1493 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z7529 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5017 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z6370,Z1736,Z1736⟩,Z2787,Z4134⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4498 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1183,Z5436,Z1183,Z1183⟩,⟨(R u44 Z2140 44),(R Z7190 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3328⟩,⟨⟨Z455,(R Z4757 u8 8),Z455,Z455⟩,⟨Z1380,Z5693,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R (R Z7451 u80 80) u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3641⟩,⟨⟨Z594,(R (R (R Z4894 u8 8) u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1528 93),Z6106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z7558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4007 u8 8)⟩,⟨⟨Z936,(R Z5059 u79 79),Z936,Z936⟩,⟨(R u44 Z1823 44),Z6470,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u60 Z2962 60),(R Z4198 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1936,Z6614,Z1936,Z1936⟩,(R u127 Z3043 127)⟩,⟨⟨Z283,Z4596,Z283,Z283⟩,⟨Z1241,(R (R Z5495 u56 56) u120 120),Z1241,Z1241⟩,⟨(R Z2238 u108 108),(R Z7291 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3463⟩,⟨⟨Z501,(R (R Z4805 u8 8) u103 103),Z501,Z501⟩,⟨(R u60 Z1423 60),(R Z5763 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7493,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3758⟩,⟨⟨(R Z719 u80 80),(R Z4935 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z6246,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7770,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4374,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1098,(R Z5253 u79 79),Z1098,Z1098⟩,⟨(R Z1975 u98 98),Z6979,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3195⟩,⟨⟨Z315,(R (R Z4659 u56 56) u120 120),Z315,Z315⟩,⟨Z1323,(R (R Z5577 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7399 u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3521⟩,⟨⟨Z529,(R Z4838 u8 8),Z529,Z529⟩,⟨(R Z1462 u124 124),(R (R Z5807 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2505 49),Z7513,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3830⟩,⟨⟨Z789,(R (R Z4998 u56 56) u120 120),Z789,Z789⟩,⟨(R Z1657 u80 80),(R Z6318 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2768,Z4096⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4423,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1145,(R (R (R Z5294 u56 56) u79 79) u120 120),Z1145,Z1145⟩,⟨Z2071,Z7084,Z2071,Z2071⟩,(R u127 Z3293 127)⟩,⟨⟨(R u68 Z386 68),(R Z4740 u8 8),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1353,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R Z7430 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596⟩,⟨⟨(R Z563 u79 79),(R Z4866 u8 8),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1500,(R Z6042 u80 80),Z1500,Z1500⟩,⟨Z2522,Z7535,Z2522,Z2522⟩,(R Z3976 u8 8)⟩,⟨⟨(R Z905 u20 20),(R (R Z5025 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,(R u127 Z2828 127),Z4147⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4523 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z5449,Z1197,Z1197⟩,⟨Z2156,(R Z7200 u80 80),Z2156,Z2156⟩,Z3372⟩,⟨⟨Z471,(R (R (R Z4764 u8 8) u56 56) u120 120),Z471,Z471⟩,⟨Z1393,Z5711,Z1393,Z1393⟩,⟨(R u109 Z2357 109),(R Z7463 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3649⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u93 Z1532 93),Z6122,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),Z7638,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4013 u8 8)⟩,⟨⟨(R Z959 u20 20),(R Z5068 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,Z6486,Z1830,Z1830⟩,Z2982,(R Z4210 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22155 ok22155)
